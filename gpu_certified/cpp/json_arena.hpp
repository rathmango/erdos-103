#pragma once
/**
 * json_arena.hpp — High-speed, zero-float-corruption flat arena JSON parser + zlib
 * gzip reader for Layer-1 C++20 proof replay.
 *
 * Preserves exact 64-bit signed integers (`JKind::Int64`) AND exact raw decimal token
 * slices (`JKind::RawNum`) for >64-bit integers (`D_digits_30`, 30-digit `nine.diameter`),
 * so zero precision is ever lost to IEEE double conversion.
 */

#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#include <string_view>
#include <vector>
#include <zlib.h>

#include "exact_bigint.hpp"

namespace p103 {

// ---------------------------------------------------------------------------
// Bounded-Memory Streaming Gzip / Plain File JSON Reader (< 256 KiB buffer)
// ---------------------------------------------------------------------------

class JsonByteStream {
public:
    explicit JsonByteStream(const std::string& path) : path_(path), buf_(65536) {
        FILE* probe = std::fopen(path.c_str(), "rb");
        verify_check(probe != nullptr, "Failed to open file: " + path);
        unsigned char magic[2] = {0, 0};
        size_t n_magic = std::fread(magic, 1, 2, probe);
        std::fclose(probe);

        is_gz_ = (n_magic == 2 && magic[0] == 0x1f && magic[1] == 0x8b);
        if (is_gz_) {
            gz_ = gzopen(path.c_str(), "rb");
            verify_check(gz_ != nullptr, "gzopen failed: " + path);
            gzbuffer(gz_, 65536);
        } else {
            fp_ = std::fopen(path.c_str(), "rb");
            verify_check(fp_ != nullptr, "fopen failed: " + path);
        }
    }

    ~JsonByteStream() {
        if (gz_ != nullptr) {
            gzclose(gz_);
            gz_ = nullptr;
        }
        if (fp_ != nullptr) {
            std::fclose(fp_);
            fp_ = nullptr;
        }
    }

    JsonByteStream(const JsonByteStream&) = delete;
    JsonByteStream& operator=(const JsonByteStream&) = delete;

    void close_checked() {
        if (gz_ != nullptr) {
            gzFile g = gz_;
            gz_ = nullptr;
            int rc = gzclose(g);
            verify_check(rc == Z_OK, "gzclose failed on " + path_);
        }
        if (fp_ != nullptr) {
            FILE* f = fp_;
            fp_ = nullptr;
            int rc = std::fclose(f);
            verify_check(rc == 0, "fclose failed on " + path_);
        }
    }

    int peek() {
        if (buf_pos_ < buf_len_) {
            return static_cast<unsigned char>(buf_[buf_pos_]);
        }
        if (!refill()) return EOF;
        return static_cast<unsigned char>(buf_[buf_pos_]);
    }

    int get() {
        int c = peek();
        if (c != EOF) ++buf_pos_;
        return c;
    }

    bool eof() {
        return peek() == EOF;
    }

    void skip_ws() {
        while (true) {
            while (buf_pos_ < buf_len_) {
                unsigned char c = static_cast<unsigned char>(buf_[buf_pos_]);
                if (c == ' ' || c == '\n' || c == '\r' || c == '\t') {
                    ++buf_pos_;
                } else {
                    return;
                }
            }
            if (!refill()) return;
        }
    }

    void expect_char(char expected) {
        skip_ws();
        int c = get();
        verify_check(c == static_cast<unsigned char>(expected),
                     std::string("Expected '") + expected + "' in JSON stream");
    }

    int64_t read_strict_int64() {
        skip_ws();
        // Fast in-buffer raw pointer path (handles >99.9% of integers without per-char calls)
        if (buf_pos_ + 24 <= buf_len_) {
            const char* base = buf_.data();
            size_t p = buf_pos_;
            const size_t start = p;
            if (base[p] == '-') ++p;
            verify_check(base[p] >= '0' && base[p] <= '9', "Expected strict 64-bit integer in JSON");
            if (base[p] == '0') {
                ++p;
                char nxt = base[p];
                verify_check(!(nxt >= '0' && nxt <= '9') && nxt != '.' && nxt != 'e' && nxt != 'E',
                             "Expected strict 64-bit integer in JSON");
            } else {
                while (p < buf_len_ && base[p] >= '0' && base[p] <= '9') ++p;
                if (p < buf_len_) {
                    char nxt = base[p];
                    verify_check(nxt != '.' && nxt != 'e' && nxt != 'E',
                                 "Expected strict 64-bit integer in JSON");
                    int64_t val = 0;
                    auto [ptr, ec] = std::from_chars(base + start, base + p, val);
                    verify_check(ec == std::errc() && ptr == base + p,
                                 "Integer out of strict 64-bit signed range in JSON");
                    buf_pos_ = p;
                    return val;
                }
            }
            if (p < buf_len_) {
                int64_t val = 0;
                auto [ptr, ec] = std::from_chars(base + start, base + p, val);
                verify_check(ec == std::errc() && ptr == base + p,
                             "Integer out of strict 64-bit signed range in JSON");
                buf_pos_ = p;
                return val;
            }
        }

        char num_buf[32];
        size_t len = 0;
        int c = peek();
        if (c == '-') {
            num_buf[len++] = static_cast<char>(get());
            c = peek();
        }
        verify_check(c >= '0' && c <= '9', "Expected strict 64-bit integer in JSON");
        if (c == '0') {
            num_buf[len++] = static_cast<char>(get());
            int nxt = peek();
            verify_check(!(nxt >= '0' && nxt <= '9') && nxt != '.' && nxt != 'e' && nxt != 'E',
                         "Expected strict 64-bit integer in JSON");
        } else {
            while (peek() >= '0' && peek() <= '9') {
                verify_check(len < 24, "Integer token exceeds 64-bit range in JSON");
                num_buf[len++] = static_cast<char>(get());
            }
            int nxt = peek();
            verify_check(nxt != '.' && nxt != 'e' && nxt != 'E',
                         "Expected strict 64-bit integer in JSON");
        }
        int64_t val = 0;
        auto [ptr, ec] = std::from_chars(num_buf, num_buf + len, val);
        verify_check(ec == std::errc() && ptr == num_buf + len,
                     "Integer out of strict 64-bit signed range in JSON");
        return val;
    }

    // Reads a JSON string literal (`"..."`), optionally appending the raw JSON token
    // (including quotes & escapes) to `raw_out`, and optionally writing unescaped bytes to `decoded_out`.
    void read_string_token(std::string* raw_out, std::string* decoded_out) {
        skip_ws();
        int q = get();
        verify_check(q == '"', "Expected '\"' at start of JSON string");
        if (raw_out) raw_out->push_back('"');
        if (decoded_out) decoded_out->clear();

        while (true) {
            int c = get();
            verify_check(c != EOF, "Unterminated JSON string in stream");
            verify_check(c >= 0x20, "Unescaped control char in JSON string");
            if (c == '"') {
                if (raw_out) raw_out->push_back('"');
                return;
            }
            if (c != '\\') {
                char ch = static_cast<char>(c);
                if (raw_out) raw_out->push_back(ch);
                if (decoded_out) decoded_out->push_back(ch);
            } else {
                int esc = get();
                verify_check(esc != EOF, "Unterminated escape in JSON string");
                if (raw_out) {
                    raw_out->push_back('\\');
                    raw_out->push_back(static_cast<char>(esc));
                }
                switch (esc) {
                    case '"':  if (decoded_out) decoded_out->push_back('"'); break;
                    case '\\': if (decoded_out) decoded_out->push_back('\\'); break;
                    case '/':  if (decoded_out) decoded_out->push_back('/'); break;
                    case 'b':  if (decoded_out) decoded_out->push_back('\b'); break;
                    case 'f':  if (decoded_out) decoded_out->push_back('\f'); break;
                    case 'n':  if (decoded_out) decoded_out->push_back('\n'); break;
                    case 'r':  if (decoded_out) decoded_out->push_back('\r'); break;
                    case 't':  if (decoded_out) decoded_out->push_back('\t'); break;
                    case 'u': {
                        uint32_t cp = 0;
                        for (int k = 0; k < 4; ++k) {
                            int hc = get();
                            verify_check(hc != EOF, "Truncated \\u escape in JSON string");
                            if (raw_out) raw_out->push_back(static_cast<char>(hc));
                            cp <<= 4;
                            if (hc >= '0' && hc <= '9') cp |= static_cast<uint32_t>(hc - '0');
                            else if (hc >= 'a' && hc <= 'f') cp |= static_cast<uint32_t>(10 + hc - 'a');
                            else if (hc >= 'A' && hc <= 'F') cp |= static_cast<uint32_t>(10 + hc - 'A');
                            else throw VerifyError("Invalid hex digit in \\u escape");
                        }
                        if (decoded_out) {
                            if (cp < 0x80) {
                                decoded_out->push_back(static_cast<char>(cp));
                            } else if (cp < 0x800) {
                                decoded_out->push_back(static_cast<char>(0xC0 | (cp >> 6)));
                                decoded_out->push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                            } else {
                                decoded_out->push_back(static_cast<char>(0xE0 | (cp >> 12)));
                                decoded_out->push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
                                decoded_out->push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                            }
                        }
                        break;
                    }
                    default:
                        throw VerifyError("Invalid string escape in JSON stream");
                }
            }
        }
    }

    // Strictly validates and either captures (`out != nullptr`, appending compact JSON)
    // or skips (`out == nullptr`, O(depth) memory) exactly ONE complete JSON value.
    void scan_value(std::string* out) {
        enum class State : uint8_t { Value, KeyInObj };
        State st = State::Value;
        br_stack_.clear();

        auto emit = [&](char ch) {
            if (out) out->push_back(ch);
        };
        auto expect_lit = [&](const char* lit, size_t len) {
            for (size_t i = 0; i < len; ++i) {
                int c = get();
                verify_check(c == static_cast<unsigned char>(lit[i]), "Invalid JSON literal in stream");
                emit(lit[i]);
            }
        };

        while (true) {
            if (st == State::KeyInObj) {
                skip_ws();
                verify_check(peek() == '"', "Expected string key in JSON object");
                read_string_token(out, nullptr);
                skip_ws();
                verify_check(get() == ':', "Expected ':' after key in JSON object");
                emit(':');
                st = State::Value;
            }

            skip_ws();
            int c = peek();
            verify_check(c != EOF, "Unexpected EOF while scanning JSON value");

            if (c == '{') {
                get();
                emit('{');
                skip_ws();
                if (peek() == '}') {
                    get();
                    emit('}');
                } else {
                    br_stack_.push_back('{');
                    st = State::KeyInObj;
                    continue;
                }
            } else if (c == '[') {
                get();
                emit('[');
                skip_ws();
                if (peek() == ']') {
                    get();
                    emit(']');
                } else {
                    br_stack_.push_back('[');
                    st = State::Value;
                    continue;
                }
            } else if (c == '"') {
                read_string_token(out, nullptr);
            } else if (c == '-' || (c >= '0' && c <= '9')) {
                if (c == '-') {
                    get();
                    emit('-');
                }
                int d0 = peek();
                verify_check(d0 >= '0' && d0 <= '9', "Malformed JSON number in stream");
                if (d0 == '0') {
                    get();
                    emit('0');
                    int nxt = peek();
                    verify_check(!(nxt >= '0' && nxt <= '9'), "Leading zero in JSON number");
                } else {
                    while (peek() >= '0' && peek() <= '9') {
                        emit(static_cast<char>(get()));
                    }
                }
                if (peek() == '.') {
                    emit(static_cast<char>(get()));
                    verify_check(peek() >= '0' && peek() <= '9', "Malformed fraction in JSON number");
                    while (peek() >= '0' && peek() <= '9') {
                        emit(static_cast<char>(get()));
                    }
                }
                if (peek() == 'e' || peek() == 'E') {
                    emit(static_cast<char>(get()));
                    if (peek() == '+' || peek() == '-') {
                        emit(static_cast<char>(get()));
                    }
                    verify_check(peek() >= '0' && peek() <= '9', "Malformed exponent in JSON number");
                    while (peek() >= '0' && peek() <= '9') {
                        emit(static_cast<char>(get()));
                    }
                }
            } else if (c == 't') {
                expect_lit("true", 4);
            } else if (c == 'f') {
                expect_lit("false", 5);
            } else if (c == 'n') {
                expect_lit("null", 4);
            } else {
                throw VerifyError("Unexpected token in JSON stream");
            }

            // Finished one value; close or advance enclosing containers
            while (true) {
                if (br_stack_.empty()) {
                    return;
                }
                skip_ws();
                int sep = get();
                if (br_stack_.back() == '[') {
                    if (sep == ',') {
                        emit(',');
                        st = State::Value;
                        break;
                    }
                    if (sep == ']') {
                        emit(']');
                        br_stack_.pop_back();
                        continue;
                    }
                    throw VerifyError("Expected ',' or ']' in JSON array");
                } else {
                    if (sep == ',') {
                        emit(',');
                        st = State::KeyInObj;
                        break;
                    }
                    if (sep == '}') {
                        emit('}');
                        br_stack_.pop_back();
                        continue;
                    }
                    throw VerifyError("Expected ',' or '}' in JSON object");
                }
            }
        }
    }

private:
    bool refill() {
        if (eof_) return false;
        buf_pos_ = 0;
        if (is_gz_) {
            int r = gzread(gz_, buf_.data(), static_cast<unsigned int>(buf_.size()));
            if (r < 0) {
                int errnum = 0;
                const char* em = gzerror(gz_, &errnum);
                throw VerifyError("gzread error on " + path_ + ": " + (em ? em : "unknown"));
            }
            if (r == 0) {
                buf_len_ = 0;
                eof_ = true;
                return false;
            }
            buf_len_ = static_cast<size_t>(r);
            return true;
        } else {
            size_t r = std::fread(buf_.data(), 1, buf_.size(), fp_);
            if (r == 0) {
                verify_check(std::ferror(fp_) == 0, "fread error on " + path_);
                buf_len_ = 0;
                eof_ = true;
                return false;
            }
            buf_len_ = r;
            return true;
        }
    }

    std::string path_;
    bool is_gz_ = false;
    gzFile gz_ = nullptr;
    FILE* fp_ = nullptr;
    std::vector<char> buf_;
    size_t buf_pos_ = 0;
    size_t buf_len_ = 0;
    bool eof_ = false;
    std::vector<char> br_stack_;
};

// Lightweight zero-allocation cursor over an in-memory JSON slice (used by bounded OpenMP workers)
class MemJsonCursor {
public:
    explicit MemJsonCursor(std::string_view sv) : sv_(sv), pos_(0) {}

    int peek() const {
        return (pos_ < sv_.size()) ? static_cast<unsigned char>(sv_[pos_]) : EOF;
    }

    int get() {
        return (pos_ < sv_.size()) ? static_cast<unsigned char>(sv_[pos_++]) : EOF;
    }

    bool eof() {
        skip_ws();
        return pos_ >= sv_.size();
    }

    void skip_ws() {
        const char* p = sv_.data();
        const size_t n = sv_.size();
        while (pos_ < n) {
            unsigned char c = static_cast<unsigned char>(p[pos_]);
            if (c == ' ' || c == '\n' || c == '\r' || c == '\t') ++pos_;
            else break;
        }
    }

    void expect_char(char expected) {
        skip_ws();
        int c = get();
        verify_check(c == static_cast<unsigned char>(expected),
                     std::string("Expected '") + expected + "' in JSON slice");
    }

    void read_string_token(std::string* raw_out, std::string* decoded_out) {
        skip_ws();
        verify_check(get() == '"', "Expected '\"' in JSON slice");
        if (raw_out) raw_out->push_back('"');
        if (decoded_out) decoded_out->clear();
        while (true) {
            int c = get();
            verify_check(c != EOF && c >= 0x20, "Unterminated or invalid JSON string in slice");
            if (c == '"') {
                if (raw_out) raw_out->push_back('"');
                return;
            }
            if (c != '\\') {
                if (raw_out) raw_out->push_back(static_cast<char>(c));
                if (decoded_out) decoded_out->push_back(static_cast<char>(c));
            } else {
                int esc = get();
                verify_check(esc != EOF, "Unterminated escape in JSON slice");
                if (raw_out) {
                    raw_out->push_back('\\');
                    raw_out->push_back(static_cast<char>(esc));
                }
                switch (esc) {
                    case '"':  if (decoded_out) decoded_out->push_back('"'); break;
                    case '\\': if (decoded_out) decoded_out->push_back('\\'); break;
                    case '/':  if (decoded_out) decoded_out->push_back('/'); break;
                    case 'b':  if (decoded_out) decoded_out->push_back('\b'); break;
                    case 'f':  if (decoded_out) decoded_out->push_back('\f'); break;
                    case 'n':  if (decoded_out) decoded_out->push_back('\n'); break;
                    case 'r':  if (decoded_out) decoded_out->push_back('\r'); break;
                    case 't':  if (decoded_out) decoded_out->push_back('\t'); break;
                    default: throw VerifyError("Unsupported escape in proof tree tag");
                }
            }
        }
    }

    int64_t read_strict_int64() {
        skip_ws();
        size_t start = pos_;
        const char* p = sv_.data();
        const size_t n = sv_.size();
        if (pos_ < n && p[pos_] == '-') ++pos_;
        verify_check(pos_ < n && p[pos_] >= '0' && p[pos_] <= '9',
                     "Expected strict 64-bit integer in JSON slice");
        if (p[pos_] == '0') {
            ++pos_;
            verify_check(pos_ == n || (!(p[pos_] >= '0' && p[pos_] <= '9') &&
                         p[pos_] != '.' && p[pos_] != 'e' && p[pos_] != 'E'),
                         "Expected strict 64-bit integer in JSON slice");
        } else {
            while (pos_ < n && p[pos_] >= '0' && p[pos_] <= '9') ++pos_;
            verify_check(pos_ == n || (p[pos_] != '.' && p[pos_] != 'e' && p[pos_] != 'E'),
                         "Expected strict 64-bit integer in JSON slice");
        }
        int64_t val = 0;
        auto [ptr, ec] = std::from_chars(p + start, p + pos_, val);
        verify_check(ec == std::errc() && ptr == p + pos_,
                     "Integer out of strict 64-bit signed range in JSON slice");
        return val;
    }

private:
    std::string_view sv_;
    size_t pos_ = 0;
};

inline std::string read_raw_or_gzip_file(const std::string& path) {
    FILE* fp = std::fopen(path.c_str(), "rb");
    verify_check(fp != nullptr, "Failed to open file: " + path);
    unsigned char magic[2] = {0, 0};
    size_t n_magic = std::fread(magic, 1, 2, fp);
    std::fclose(fp);

    bool is_gz = (n_magic == 2 && magic[0] == 0x1f && magic[1] == 0x8b);
    if (!is_gz) {
        std::ifstream ifs(path, std::ios::binary | std::ios::ate);
        verify_check(static_cast<bool>(ifs), "Failed to open plain file: " + path);
        std::streamsize sz = ifs.tellg();
        ifs.seekg(0, std::ios::beg);
        std::string out(static_cast<size_t>(sz), '\0');
        if (sz > 0) {
            verify_check(static_cast<bool>(ifs.read(out.data(), sz)), "Failed reading file: " + path);
        }
        return out;
    }

    gzFile gz = gzopen(path.c_str(), "rb");
    verify_check(gz != nullptr, "gzopen failed: " + path);
    gzbuffer(gz, 1 << 18);
    std::string out;
    out.reserve(32 * 1024 * 1024);
    std::vector<char> chunk(1 << 20);
    while (true) {
        int r = gzread(gz, chunk.data(), static_cast<unsigned int>(chunk.size()));
        if (r < 0) {
            int errnum = 0;
            const char* em = gzerror(gz, &errnum);
            std::string msg = em ? em : "unknown gzread error";
            gzclose(gz);
            throw VerifyError("gzread error on " + path + ": " + msg);
        }
        if (r == 0) break;
        out.append(chunk.data(), static_cast<size_t>(r));
    }
    int close_rc = gzclose(gz);
    verify_check(close_rc == Z_OK, "gzclose failed on " + path);
    return out;
}

enum class JKind : uint8_t {
    Null = 0,
    Bool = 1,
    Int64 = 2,
    RawNum = 3,
    Str = 4,
    Arr = 5,
    Obj = 6,
};

struct JNode {
    JKind kind = JKind::Null;
    uint8_t bool_val = 0;
    uint32_t len = 0;   // string length, array size, or object kv count
    union {
        int64_t i64;
        uint32_t off;   // byte offset into text/str_pool, or start index in arr_items / obj_items
    } u{0};
};

struct JKV {
    uint32_t key_off = 0;
    uint32_t key_len = 0;
    uint32_t val_idx = 0;
};

struct JsonArena {
    std::string src;
    std::string unescaped_pool;  // only used when strings contain backslash escapes
    std::vector<JNode> nodes;
    std::vector<uint32_t> arr_items;
    std::vector<JKV> obj_items;
    uint32_t root = 0;

    void parse(std::string&& raw) {
        src = std::move(raw);
        nodes.clear();
        arr_items.clear();
        obj_items.clear();
        unescaped_pool.clear();

        size_t est = std::max<size_t>(1024, src.size() / 6);
        nodes.reserve(est);
        arr_items.reserve(est);

        size_t pos = 0;
        skip_ws(pos);
        root = parse_value(pos);
        skip_ws(pos);
        verify_check(pos == src.size(), "Trailing garbage after JSON root");
    }

    // Reuses arena buffers across streamed root subtrees while capping retained capacity
    // so steady-state per-thread memory never stays bloated after a single large root.
    void reset_capped(size_t max_keep_nodes = 16384, size_t max_keep_bytes = 262144) {
        nodes.clear();
        arr_items.clear();
        obj_items.clear();
        unescaped_pool.clear();
        src.clear();
        if (nodes.capacity() > max_keep_nodes) {
            std::vector<JNode>().swap(nodes);
        }
        if (arr_items.capacity() > max_keep_nodes * 2) {
            std::vector<uint32_t>().swap(arr_items);
        }
        if (obj_items.capacity() > max_keep_nodes) {
            std::vector<JKV>().swap(obj_items);
        }
        if (unescaped_pool.capacity() > max_keep_bytes) {
            std::string().swap(unescaped_pool);
        }
        if (src.capacity() > max_keep_bytes) {
            std::string().swap(src);
        }
    }

    void skip_ws(size_t& pos) const {
        const char* p = src.data();
        const size_t n = src.size();
        while (pos < n) {
            unsigned char c = static_cast<unsigned char>(p[pos]);
            if (c == ' ' || c == '\n' || c == '\r' || c == '\t') {
                ++pos;
            } else {
                break;
            }
        }
    }

    std::pair<uint32_t, uint32_t> parse_raw_string_span(size_t& pos) {
        verify_check(pos < src.size() && src[pos] == '"', "Expected '\"' in JSON string");
        ++pos;
        size_t start = pos;
        const char* p = src.data();
        const size_t n = src.size();
        bool has_escape = false;
        while (pos < n) {
            char c = p[pos];
            if (c == '"') {
                size_t slen = pos - start;
                ++pos;
                if (!has_escape) {
                    return {static_cast<uint32_t>(start), static_cast<uint32_t>(slen)};
                }
                // Decode escape sequence into unescaped_pool (marked with MSB on off)
                uint32_t pool_start = static_cast<uint32_t>(unescaped_pool.size());
                for (size_t i = start; i < start + slen; ++i) {
                    if (p[i] != '\\') {
                        unescaped_pool.push_back(p[i]);
                    } else {
                        ++i;
                        verify_check(i < start + slen, "Truncated string escape");
                        switch (p[i]) {
                            case '"': unescaped_pool.push_back('"'); break;
                            case '\\': unescaped_pool.push_back('\\'); break;
                            case '/': unescaped_pool.push_back('/'); break;
                            case 'b': unescaped_pool.push_back('\b'); break;
                            case 'f': unescaped_pool.push_back('\f'); break;
                            case 'n': unescaped_pool.push_back('\n'); break;
                            case 'r': unescaped_pool.push_back('\r'); break;
                            case 't': unescaped_pool.push_back('\t'); break;
                            default: unescaped_pool.push_back(p[i]); break;
                        }
                    }
                }
                uint32_t pool_len = static_cast<uint32_t>(unescaped_pool.size()) - pool_start;
                return {pool_start | 0x80000000U, pool_len};
            }
            if (c == '\\') {
                has_escape = true;
                ++pos;
                verify_check(pos < n, "Unterminated escape in JSON string");
            }
            ++pos;
        }
        throw VerifyError("Unterminated JSON string");
    }

    std::string_view span_to_sv(uint32_t off, uint32_t len) const {
        if (off & 0x80000000U) {
            return std::string_view(unescaped_pool.data() + (off & 0x7FFFFFFFU), len);
        }
        return std::string_view(src.data() + off, len);
    }

    uint32_t parse_value(size_t& pos) {
        skip_ws(pos);
        verify_check(pos < src.size(), "Unexpected EOF in JSON");
        char c = src[pos];

        if (c == '[') {
            ++pos;
            uint32_t node_id = static_cast<uint32_t>(nodes.size());
            nodes.push_back(JNode{JKind::Arr, 0, 0, {0}});
            skip_ws(pos);
            if (pos < src.size() && src[pos] == ']') {
                ++pos;
                return node_id;
            }
            std::vector<uint32_t> tmp;
            tmp.reserve(8);
            while (true) {
                uint32_t child = parse_value(pos);
                tmp.push_back(child);
                skip_ws(pos);
                verify_check(pos < src.size(), "Unexpected EOF in JSON array");
                if (src[pos] == ',') {
                    ++pos;
                } else if (src[pos] == ']') {
                    ++pos;
                    break;
                } else {
                    throw VerifyError("Expected ',' or ']' in JSON array");
                }
            }
            uint32_t arr_off = static_cast<uint32_t>(arr_items.size());
            arr_items.insert(arr_items.end(), tmp.begin(), tmp.end());
            nodes[node_id].u.off = arr_off;
            nodes[node_id].len = static_cast<uint32_t>(tmp.size());
            return node_id;
        }

        if (c == '{') {
            ++pos;
            uint32_t node_id = static_cast<uint32_t>(nodes.size());
            nodes.push_back(JNode{JKind::Obj, 0, 0, {0}});
            skip_ws(pos);
            if (pos < src.size() && src[pos] == '}') {
                ++pos;
                return node_id;
            }
            std::vector<JKV> tmp;
            tmp.reserve(8);
            while (true) {
                skip_ws(pos);
                auto [koff, klen] = parse_raw_string_span(pos);
                skip_ws(pos);
                verify_check(pos < src.size() && src[pos] == ':', "Expected ':' in JSON object");
                ++pos;
                uint32_t v_id = parse_value(pos);
                tmp.push_back(JKV{koff, klen, v_id});
                skip_ws(pos);
                verify_check(pos < src.size(), "Unexpected EOF in JSON object");
                if (src[pos] == ',') {
                    ++pos;
                } else if (src[pos] == '}') {
                    ++pos;
                    break;
                } else {
                    throw VerifyError("Expected ',' or '}' in JSON object");
                }
            }
            uint32_t obj_off = static_cast<uint32_t>(obj_items.size());
            obj_items.insert(obj_items.end(), tmp.begin(), tmp.end());
            nodes[node_id].u.off = obj_off;
            nodes[node_id].len = static_cast<uint32_t>(tmp.size());
            return node_id;
        }

        if (c == '"') {
            auto [soff, slen] = parse_raw_string_span(pos);
            uint32_t node_id = static_cast<uint32_t>(nodes.size());
            JNode nd;
            nd.kind = JKind::Str;
            nd.len = slen;
            nd.u.off = soff;
            nodes.push_back(nd);
            return node_id;
        }

        if (c == '-' || (c >= '0' && c <= '9')) {
            size_t start = pos;
            bool is_int_token = true;
            if (src[pos] == '-') ++pos;
            verify_check(pos < src.size() && src[pos] >= '0' && src[pos] <= '9', "Malformed JSON number");
            if (src[pos] == '0') {
                ++pos;
                verify_check(pos == src.size() || !(src[pos] >= '0' && src[pos] <= '9'),
                             "Leading zero in JSON number");
            } else {
                while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') {
                    ++pos;
                }
            }
            if (pos < src.size() && src[pos] == '.') {
                is_int_token = false;
                ++pos;
                verify_check(pos < src.size() && src[pos] >= '0' && src[pos] <= '9',
                             "Malformed fraction in JSON number");
                while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            }
            if (pos < src.size() && (src[pos] == 'e' || src[pos] == 'E')) {
                is_int_token = false;
                ++pos;
                if (pos < src.size() && (src[pos] == '+' || src[pos] == '-')) ++pos;
                verify_check(pos < src.size() && src[pos] >= '0' && src[pos] <= '9',
                             "Malformed exponent in JSON number");
                while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
            }
            size_t tlen = pos - start;
            if (is_int_token && tlen <= 20) {
                int64_t val = 0;
                auto [ptr, ec] = std::from_chars(src.data() + start, src.data() + pos, val);
                if (ec == std::errc() && ptr == src.data() + pos) {
                    uint32_t node_id = static_cast<uint32_t>(nodes.size());
                    JNode nd;
                    nd.kind = JKind::Int64;
                    nd.u.i64 = val;
                    nodes.push_back(nd);
                    return node_id;
                }
            }
            uint32_t node_id = static_cast<uint32_t>(nodes.size());
            JNode nd;
            nd.kind = JKind::RawNum;
            nd.len = static_cast<uint32_t>(tlen);
            nd.u.off = static_cast<uint32_t>(start);
            nodes.push_back(nd);
            return node_id;
        }

        if (c == 't') {
            verify_check(pos + 4 <= src.size() && std::memcmp(src.data() + pos, "true", 4) == 0, "Invalid literal");
            pos += 4;
            uint32_t node_id = static_cast<uint32_t>(nodes.size());
            nodes.push_back(JNode{JKind::Bool, 1, 0, {0}});
            return node_id;
        }
        if (c == 'f') {
            verify_check(pos + 5 <= src.size() && std::memcmp(src.data() + pos, "false", 5) == 0, "Invalid literal");
            pos += 5;
            uint32_t node_id = static_cast<uint32_t>(nodes.size());
            nodes.push_back(JNode{JKind::Bool, 0, 0, {0}});
            return node_id;
        }
        if (c == 'n') {
            verify_check(pos + 4 <= src.size() && std::memcmp(src.data() + pos, "null", 4) == 0, "Invalid literal");
            pos += 4;
            uint32_t node_id = static_cast<uint32_t>(nodes.size());
            nodes.push_back(JNode{JKind::Null, 0, 0, {0}});
            return node_id;
        }

        throw VerifyError("Unexpected token in JSON");
    }

    // Accessor helpers
    const JNode& at(uint32_t id) const { return nodes[id]; }

    bool is_strict_int64(uint32_t id) const { return nodes[id].kind == JKind::Int64; }

    int64_t as_int64(uint32_t id) const {
        verify_check(nodes[id].kind == JKind::Int64, "Expected strict 64-bit integer in JSON");
        return nodes[id].u.i64;
    }

    BigInt as_bigint(uint32_t id) const {
        const JNode& nd = nodes[id];
        if (nd.kind == JKind::Int64) return BigInt(nd.u.i64);
        verify_check(nd.kind == JKind::RawNum || nd.kind == JKind::Str, "Expected BigInt token in JSON");
        return BigInt::from_str(span_to_sv(nd.u.off, nd.len));
    }

    std::string_view as_str(uint32_t id) const {
        const JNode& nd = nodes[id];
        verify_check(nd.kind == JKind::Str, "Expected string in JSON");
        return span_to_sv(nd.u.off, nd.len);
    }

    uint32_t arr_size(uint32_t id) const {
        verify_check(nodes[id].kind == JKind::Arr, "Expected array in JSON");
        return nodes[id].len;
    }

    uint32_t arr_elem(uint32_t id, uint32_t idx) const {
        const JNode& nd = nodes[id];
        verify_check(nd.kind == JKind::Arr && idx < nd.len, "JSON array index out of bounds");
        return arr_items[nd.u.off + idx];
    }

    int64_t find_key(uint32_t obj_id, std::string_view key) const {
        const JNode& nd = nodes[obj_id];
        verify_check(nd.kind == JKind::Obj, "Expected object in JSON");
        for (uint32_t i = 0; i < nd.len; ++i) {
            const JKV& kv = obj_items[nd.u.off + i];
            if (span_to_sv(kv.key_off, kv.key_len) == key) {
                return static_cast<int64_t>(kv.val_idx);
            }
        }
        return -1;
    }

    uint32_t req_key(uint32_t obj_id, std::string_view key) const {
        int64_t v = find_key(obj_id, key);
        verify_check(v >= 0, "Missing required JSON key: " + std::string(key));
        return static_cast<uint32_t>(v);
    }
};

}  // namespace p103
