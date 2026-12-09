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
            while (pos < src.size()) {
                char ch = src[pos];
                if (ch >= '0' && ch <= '9') {
                    ++pos;
                } else if (ch == '.' || ch == 'e' || ch == 'E' || ch == '+' || ch == '-') {
                    is_int_token = false;
                    ++pos;
                } else {
                    break;
                }
            }
            size_t tlen = pos - start;
            if (is_int_token && tlen <= 19) {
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
