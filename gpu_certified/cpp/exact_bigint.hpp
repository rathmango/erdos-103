#pragma once
/**
 * exact_bigint.hpp — Zero-dependency exact arbitrary-precision BigInt, BigRat,
 * closed rational interval RatBox (with exact outward 2^-245 dyadic sqrt), and
 * rational polynomial / Sturm root-isolation verifier for Layer-1 C++20 proof replay.
 *
 * ZERO floating-point arithmetic enters any operation in this header.
 */

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace p103 {

struct VerifyError : public std::runtime_error {
    explicit VerifyError(const std::string& msg) : std::runtime_error(msg) {}
};

inline void verify_check(bool cond, const char* msg) {
    if (!cond) {
        throw VerifyError(msg);
    }
}

inline void verify_check(bool cond, const std::string& msg) {
    if (!cond) {
        throw VerifyError(msg);
    }
}

// ---------------------------------------------------------------------------
// Unsigned Arbitrary-Precision Integer (Base 2^32, little-endian limbs)
// ---------------------------------------------------------------------------

struct BigUInt {
    std::vector<uint32_t> limbs;  // empty == 0; otherwise limbs.back() != 0

    BigUInt() = default;
    explicit BigUInt(uint64_t v) {
        if (v != 0) {
            limbs.push_back(static_cast<uint32_t>(v & 0xFFFFFFFFULL));
            uint32_t hi = static_cast<uint32_t>(v >> 32);
            if (hi != 0) limbs.push_back(hi);
        }
    }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    }

    bool is_zero() const { return limbs.empty(); }

    size_t bit_length() const {
        if (limbs.empty()) return 0;
        uint32_t top = limbs.back();
        size_t lz = __builtin_clz(top);
        return (limbs.size() - 1) * 32 + (32 - lz);
    }

    bool get_bit(size_t b) const {
        size_t idx = b >> 5;
        if (idx >= limbs.size()) return false;
        return ((limbs[idx] >> (b & 31)) & 1U) != 0;
    }

    void set_bit(size_t b) {
        size_t idx = b >> 5;
        if (idx >= limbs.size()) limbs.resize(idx + 1, 0);
        limbs[idx] |= (1U << (b & 31));
    }

    static int cmp(const BigUInt& a, const BigUInt& b) {
        if (a.limbs.size() != b.limbs.size()) {
            return a.limbs.size() < b.limbs.size() ? -1 : 1;
        }
        for (size_t i = a.limbs.size(); i-- > 0;) {
            if (a.limbs[i] != b.limbs[i]) {
                return a.limbs[i] < b.limbs[i] ? -1 : 1;
            }
        }
        return 0;
    }

    bool operator==(const BigUInt& o) const { return limbs == o.limbs; }
    bool operator!=(const BigUInt& o) const { return limbs != o.limbs; }
    bool operator<(const BigUInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigUInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigUInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigUInt& o) const { return cmp(*this, o) >= 0; }

    static BigUInt add(const BigUInt& a, const BigUInt& b) {
        BigUInt r;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        r.limbs.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t av = i < a.limbs.size() ? a.limbs[i] : 0;
            uint64_t bv = i < b.limbs.size() ? b.limbs[i] : 0;
            uint64_t s = av + bv + carry;
            r.limbs[i] = static_cast<uint32_t>(s & 0xFFFFFFFFULL);
            carry = s >> 32;
        }
        if (carry) r.limbs.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    // Assumes a >= b
    static BigUInt sub(const BigUInt& a, const BigUInt& b) {
        verify_check(a >= b, "BigUInt::sub underflow");
        BigUInt r;
        r.limbs.resize(a.limbs.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            int64_t av = a.limbs[i];
            int64_t bv = i < b.limbs.size() ? b.limbs[i] : 0;
            int64_t d = av - bv - borrow;
            if (d < 0) {
                d += (1LL << 32);
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.limbs[i] = static_cast<uint32_t>(d);
        }
        r.trim();
        return r;
    }

    static BigUInt mul(const BigUInt& a, const BigUInt& b) {
        if (a.is_zero() || b.is_zero()) return BigUInt();
        BigUInt r;
        r.limbs.assign(a.limbs.size() + b.limbs.size(), 0);
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            uint64_t carry = 0;
            uint64_t av = a.limbs[i];
            for (size_t j = 0; j < b.limbs.size(); ++j) {
                uint64_t cur = r.limbs[i + j] + av * static_cast<uint64_t>(b.limbs[j]) + carry;
                r.limbs[i + j] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                carry = cur >> 32;
            }
            size_t k = i + b.limbs.size();
            while (carry) {
                uint64_t cur = r.limbs[k] + carry;
                r.limbs[k] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                carry = cur >> 32;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    void mul_small_add(uint32_t m, uint32_t add_val) {
        uint64_t carry = add_val;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(limbs[i]) * m + carry;
            limbs[i] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        if (carry) limbs.push_back(static_cast<uint32_t>(carry));
        trim();
    }

    BigUInt shl(size_t bits) const {
        if (is_zero() || bits == 0) return *this;
        size_t word_shift = bits >> 5;
        size_t bit_shift = bits & 31;
        BigUInt r;
        r.limbs.assign(limbs.size() + word_shift + 1, 0);
        if (bit_shift == 0) {
            for (size_t i = 0; i < limbs.size(); ++i) r.limbs[i + word_shift] = limbs[i];
        } else {
            uint32_t carry = 0;
            for (size_t i = 0; i < limbs.size(); ++i) {
                uint64_t v = (static_cast<uint64_t>(limbs[i]) << bit_shift) | carry;
                r.limbs[i + word_shift] = static_cast<uint32_t>(v & 0xFFFFFFFFULL);
                carry = static_cast<uint32_t>(v >> 32);
            }
            r.limbs[limbs.size() + word_shift] = carry;
        }
        r.trim();
        return r;
    }

    BigUInt shr1() const {
        if (is_zero()) return BigUInt();
        BigUInt r;
        r.limbs.resize(limbs.size(), 0);
        uint32_t carry = 0;
        for (size_t i = limbs.size(); i-- > 0;) {
            uint32_t next_carry = (limbs[i] & 1U) << 31;
            r.limbs[i] = (limbs[i] >> 1) | carry;
            carry = next_carry;
        }
        r.trim();
        return r;
    }

    size_t ctz() const {
        if (is_zero()) return 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            if (limbs[i] != 0) {
                return i * 32 + __builtin_ctz(limbs[i]);
            }
        }
        return 0;
    }

    BigUInt shr(size_t bits) const {
        if (is_zero() || bits == 0) return *this;
        size_t word_shift = bits >> 5;
        if (word_shift >= limbs.size()) return BigUInt();
        size_t bit_shift = bits & 31;
        BigUInt r;
        r.limbs.resize(limbs.size() - word_shift, 0);
        if (bit_shift == 0) {
            for (size_t i = 0; i < r.limbs.size(); ++i) r.limbs[i] = limbs[i + word_shift];
        } else {
            for (size_t i = 0; i < r.limbs.size(); ++i) {
                uint64_t lo = limbs[i + word_shift] >> bit_shift;
                uint64_t hi = (i + word_shift + 1 < limbs.size())
                                  ? (static_cast<uint64_t>(limbs[i + word_shift + 1]) << (32 - bit_shift))
                                  : 0;
                r.limbs[i] = static_cast<uint32_t>((lo | hi) & 0xFFFFFFFFULL);
            }
        }
        r.trim();
        return r;
    }

    // Knuth D / fast normalized word-level / bitwise hybrid divmod
    static std::pair<BigUInt, BigUInt> divmod(const BigUInt& a, const BigUInt& b) {
        verify_check(!b.is_zero(), "BigUInt::divmod division by zero");
        int c = cmp(a, b);
        if (c < 0) return {BigUInt(), a};
        if (c == 0) return {BigUInt(1), BigUInt()};
        if (b.limbs.size() == 1) {
            uint64_t d = b.limbs[0];
            BigUInt q;
            q.limbs.resize(a.limbs.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.limbs.size(); i-- > 0;) {
                uint64_t cur = (rem << 32) | a.limbs[i];
                q.limbs[i] = static_cast<uint32_t>(cur / d);
                rem = cur % d;
            }
            q.trim();
            return {q, BigUInt(rem)};
        }
        // Knuth Algorithm D in base 2^32
        size_t n = b.limbs.size();
        size_t m = a.limbs.size() - n;
        uint32_t shift = __builtin_clz(b.limbs.back());
        BigUInt vn = b.shl(shift);
        BigUInt un = a.shl(shift);
        un.limbs.resize(a.limbs.size() + 1, 0);

        BigUInt q;
        q.limbs.assign(m + 1, 0);
        const uint64_t BASE = 1ULL << 32;

        for (size_t j = m + 1; j-- > 0;) {
            uint64_t num = (static_cast<uint64_t>(un.limbs[j + n]) << 32) | un.limbs[j + n - 1];
            uint64_t qhat = num / vn.limbs[n - 1];
            uint64_t rhat = num % vn.limbs[n - 1];
            while (qhat >= BASE ||
                   (n >= 2 && qhat * vn.limbs[n - 2] > (rhat << 32) + un.limbs[j + n - 2])) {
                --qhat;
                rhat += vn.limbs[n - 1];
                if (rhat >= BASE) break;
            }
            // Multiply and subtract qhat * vn from un[j .. j+n]
            int64_t borrow = 0;
            for (size_t i = 0; i < n; ++i) {
                uint64_t p = qhat * static_cast<uint64_t>(vn.limbs[i]);
                int64_t sub_v = static_cast<int64_t>(un.limbs[j + i]) -
                                static_cast<int64_t>(p & 0xFFFFFFFFULL) - borrow;
                un.limbs[j + i] = static_cast<uint32_t>(sub_v);
                borrow = static_cast<int64_t>(p >> 32) - (sub_v >> 32);
            }
            int64_t top_v = static_cast<int64_t>(un.limbs[j + n]) - borrow;
            un.limbs[j + n] = static_cast<uint32_t>(top_v);

            if (top_v < 0) {
                --qhat;
                uint64_t carry = 0;
                for (size_t i = 0; i < n; ++i) {
                    uint64_t s = static_cast<uint64_t>(un.limbs[j + i]) + vn.limbs[i] + carry;
                    un.limbs[j + i] = static_cast<uint32_t>(s & 0xFFFFFFFFULL);
                    carry = s >> 32;
                }
                un.limbs[j + n] = static_cast<uint32_t>(un.limbs[j + n] + carry);
            }
            q.limbs[j] = static_cast<uint32_t>(qhat);
        }
        q.trim();
        un.limbs.resize(n);
        un.trim();
        return {q, un.shr(shift)};
    }

    // Binary Stein GCD (fast without long division)
    static BigUInt gcd(BigUInt a, BigUInt b) {
        if (a.is_zero()) return b;
        if (b.is_zero()) return a;
        size_t sa = a.ctz();
        size_t sb = b.ctz();
        size_t common = std::min(sa, sb);
        a = a.shr(sa);
        while (!b.is_zero()) {
            b = b.shr(b.ctz());
            if (a > b) std::swap(a, b);
            b = sub(b, a);
        }
        return a.shl(common);
    }

    // Exact integer floor square root: r^2 <= *this < (r + 1)^2
    BigUInt isqrt() const {
        if (is_zero()) return BigUInt();
        size_t bits = bit_length();
        BigUInt x = BigUInt(1).shl((bits + 1) / 2);
        while (true) {
            auto [q, _] = divmod(*this, x);
            BigUInt nx = add(x, q).shr1();
            if (nx >= x) break;
            x = std::move(nx);
        }
        // Guaranteed exact floor check
        while (mul(x, x) > *this) {
            x = sub(x, BigUInt(1));
        }
        BigUInt xp1 = add(x, BigUInt(1));
        while (mul(xp1, xp1) <= *this) {
            x = xp1;
            xp1 = add(x, BigUInt(1));
        }
        return x;
    }

    static BigUInt from_dec(std::string_view s) {
        verify_check(!s.empty(), "empty BigUInt string");
        BigUInt r;
        for (char ch : s) {
            verify_check(ch >= '0' && ch <= '9', "non-digit in BigUInt::from_dec");
            r.mul_small_add(10, static_cast<uint32_t>(ch - '0'));
        }
        return r;
    }

    static BigUInt pow10(uint32_t exp) {
        BigUInt r(1);
        BigUInt base(10);
        uint32_t e = exp;
        while (e > 0) {
            if (e & 1U) r = mul(r, base);
            e >>= 1U;
            if (e > 0) base = mul(base, base);
        }
        return r;
    }
};

// ---------------------------------------------------------------------------
// Signed Arbitrary-Precision Integer
// ---------------------------------------------------------------------------

struct BigInt {
    int sign = 0;  // -1, 0, +1
    BigUInt mag;

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) {
            sign = 0;
        } else if (v > 0) {
            sign = 1;
            mag = BigUInt(static_cast<uint64_t>(v));
        } else {
            sign = -1;
            uint64_t uv = (v == INT64_MIN) ? (1ULL << 63) : static_cast<uint64_t>(-v);
            mag = BigUInt(uv);
        }
    }
    BigInt(int s, BigUInt m) : sign(m.is_zero() ? 0 : s), mag(std::move(m)) {}

    bool is_zero() const { return sign == 0; }

    static BigInt from_str(std::string_view s) {
        verify_check(!s.empty(), "empty BigInt string");
        int sgn = 1;
        if (s[0] == '-') {
            sgn = -1;
            s.remove_prefix(1);
        } else if (s[0] == '+') {
            s.remove_prefix(1);
        }
        BigUInt m = BigUInt::from_dec(s);
        return BigInt(sgn, std::move(m));
    }

    BigInt operator-() const { return BigInt(-sign, mag); }
    BigInt abs_val() const { return BigInt(sign == 0 ? 0 : 1, mag); }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.sign != b.sign) return a.sign < b.sign ? -1 : 1;
        if (a.sign == 0) return 0;
        int mc = BigUInt::cmp(a.mag, b.mag);
        return a.sign > 0 ? mc : -mc;
    }

    bool operator==(const BigInt& o) const { return sign == o.sign && mag == o.mag; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    BigInt operator+(const BigInt& o) const {
        if (sign == 0) return o;
        if (o.sign == 0) return *this;
        if (sign == o.sign) return BigInt(sign, BigUInt::add(mag, o.mag));
        int mc = BigUInt::cmp(mag, o.mag);
        if (mc == 0) return BigInt();
        if (mc > 0) return BigInt(sign, BigUInt::sub(mag, o.mag));
        return BigInt(o.sign, BigUInt::sub(o.mag, mag));
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt();
        return BigInt(sign * o.sign, BigUInt::mul(mag, o.mag));
    }
};

// ---------------------------------------------------------------------------
// Exact Reduced Rational Number (num / den, den > 0, gcd(|num|, den) == 1)
// ---------------------------------------------------------------------------

struct BigRat {
    BigInt num;
    BigUInt den{1};

    BigRat() : num(0), den(1) {}
    BigRat(int64_t n) : num(n), den(1) {}
    BigRat(int64_t n, int64_t d) {
        verify_check(d != 0, "BigRat zero denominator");
        const bool neg_d = (d < 0);
        const uint64_t ud = neg_d
            ? ((~static_cast<uint64_t>(d)) + 1ULL)
            : static_cast<uint64_t>(d);
        num = neg_d ? (-BigInt(n)) : BigInt(n);
        den = BigUInt(ud);
        normalize();
    }
    BigRat(BigInt n, BigUInt d) : num(std::move(n)), den(std::move(d)) {
        verify_check(!den.is_zero(), "BigRat zero denominator");
        normalize();
    }

    void normalize() {
        if (num.is_zero()) {
            den = BigUInt(1);
            return;
        }
        if (den == BigUInt(1)) return;
        BigUInt g = BigUInt::gcd(num.mag, den);
        if (g > BigUInt(1)) {
            num.mag = BigUInt::divmod(num.mag, g).first;
            den = BigUInt::divmod(den, g).first;
        }
    }

    static BigRat from_str(std::string_view s) {
        auto pos = s.find('/');
        if (pos == std::string_view::npos) {
            return BigRat(BigInt::from_str(s), BigUInt(1));
        }
        BigInt n = BigInt::from_str(s.substr(0, pos));
        BigUInt d = BigUInt::from_dec(s.substr(pos + 1));
        return BigRat(std::move(n), std::move(d));
    }

    bool is_zero() const { return num.is_zero(); }
    int sign() const { return num.sign; }

    BigRat operator-() const {
        BigRat r;
        r.num = -num;
        r.den = den;
        return r;
    }

    BigRat abs_val() const {
        BigRat r;
        r.num = num.abs_val();
        r.den = den;
        return r;
    }

    static int cmp(const BigRat& a, const BigRat& b) {
        if (a.num.sign != b.num.sign) return a.num.sign < b.num.sign ? -1 : 1;
        if (a.num.sign == 0) return 0;
        BigInt lhs(a.num.sign, BigUInt::mul(a.num.mag, b.den));
        BigInt rhs(b.num.sign, BigUInt::mul(b.num.mag, a.den));
        return BigInt::cmp(lhs, rhs);
    }

    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigRat& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigRat& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigRat& o) const { return cmp(*this, o) >= 0; }

    BigRat operator+(const BigRat& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        if (den == o.den) return BigRat(num + o.num, den);
        BigInt n = num * BigInt(1, o.den) + o.num * BigInt(1, den);
        BigUInt d = BigUInt::mul(den, o.den);
        return BigRat(std::move(n), std::move(d));
    }

    BigRat operator-(const BigRat& o) const { return *this + (-o); }

    BigRat operator*(const BigRat& o) const {
        if (is_zero() || o.is_zero()) return BigRat();
        return BigRat(num * o.num, BigUInt::mul(den, o.den));
    }

    BigRat operator/(const BigRat& o) const {
        verify_check(!o.is_zero(), "BigRat division by zero");
        BigInt n = num * BigInt(o.num.sign, o.den);
        BigUInt d = BigUInt::mul(den, o.num.mag);
        return BigRat(std::move(n), std::move(d));
    }
};

// ---------------------------------------------------------------------------
// Closed Rational Interval RatBox (Outward 2^-245 dyadic sqrt)
// ---------------------------------------------------------------------------

struct RatBox {
    BigRat lo;
    BigRat hi;

    RatBox() = default;
    explicit RatBox(BigRat v) : lo(v), hi(std::move(v)) {}
    RatBox(BigRat l, BigRat h) : lo(std::move(l)), hi(std::move(h)) {
        verify_check(lo <= hi, "RatBox reversed interval");
    }

    bool inside(const BigRat& a, const BigRat& b) const { return a <= lo && hi <= b; }

    RatBox operator+(const RatBox& o) const { return RatBox(lo + o.lo, hi + o.hi); }
    RatBox operator-(const RatBox& o) const { return RatBox(lo - o.hi, hi - o.lo); }
    RatBox operator-() const { return RatBox(-hi, -lo); }

    RatBox operator*(const RatBox& o) const {
        BigRat p1 = lo * o.lo;
        BigRat p2 = lo * o.hi;
        BigRat p3 = hi * o.lo;
        BigRat p4 = hi * o.hi;
        BigRat mn = std::min({p1, p2, p3, p4});
        BigRat mx = std::max({p1, p2, p3, p4});
        return RatBox(std::move(mn), std::move(mx));
    }

    RatBox operator/(const RatBox& o) const {
        verify_check(o.lo > BigRat(0) || o.hi < BigRat(0), "RatBox division across zero");
        BigRat one(1);
        return (*this) * RatBox(one / o.hi, one / o.lo);
    }

    RatBox square() const {
        BigRat a = lo * lo;
        BigRat b = hi * hi;
        if (lo <= BigRat(0) && BigRat(0) <= hi) {
            return RatBox(BigRat(0), std::max(a, b));
        }
        return RatBox(std::min(a, b), std::max(a, b));
    }

    RatBox sqrt_outward() const {
        verify_check(lo >= BigRat(0), "RatBox::sqrt_outward negative input");
        BigUInt scale = BigUInt(1).shl(245);
        // lo_int = isqrt((lo.num * 2^490) // lo.den)
        BigUInt lo_scaled = lo.num.mag.shl(490);
        BigUInt lo_q = BigUInt::divmod(lo_scaled, lo.den).first;
        BigUInt lo_int = lo_q.isqrt();

        BigUInt hi_scaled = hi.num.mag.shl(490);
        BigUInt hi_q = BigUInt::divmod(hi_scaled, hi.den).first;
        BigUInt hi_int = hi_q.isqrt();
        if (BigUInt::mul(BigUInt::mul(hi_int, hi_int), hi.den) < hi_scaled) {
            hi_int = BigUInt::add(hi_int, BigUInt(1));
        }
        return RatBox(BigRat(BigInt(1, lo_int), scale), BigRat(BigInt(1, hi_int), scale));
    }
};

// ---------------------------------------------------------------------------
// Exact Rational Polynomials & Sturm / Modular Irreducibility Helpers
// ---------------------------------------------------------------------------

using RatPoly = std::vector<BigRat>;

inline void poly_trim(RatPoly& p) {
    while (!p.empty() && p.back().is_zero()) p.pop_back();
}

inline RatPoly poly_add(const RatPoly& a, const RatPoly& b, int sign = 1) {
    size_t m = std::max(a.size(), b.size());
    RatPoly out(m, BigRat(0));
    for (size_t i = 0; i < a.size(); ++i) out[i] = out[i] + a[i];
    for (size_t i = 0; i < b.size(); ++i) {
        out[i] = (sign >= 0) ? (out[i] + b[i]) : (out[i] - b[i]);
    }
    poly_trim(out);
    return out;
}

inline RatPoly poly_mul(const RatPoly& a, const RatPoly& b) {
    if (a.empty() || b.empty()) return {};
    RatPoly out(a.size() + b.size() - 1, BigRat(0));
    for (size_t i = 0; i < a.size(); ++i) {
        if (!a[i].is_zero()) {
            for (size_t j = 0; j < b.size(); ++j) {
                if (!b[j].is_zero()) {
                    out[i + j] = out[i + j] + a[i] * b[j];
                }
            }
        }
    }
    poly_trim(out);
    return out;
}

inline RatPoly poly_rem(RatPoly a, RatPoly b) {
    poly_trim(a);
    poly_trim(b);
    verify_check(!b.empty(), "poly_rem division by zero");
    size_t db = b.size() - 1;
    const BigRat& lb = b.back();
    while (a.size() >= b.size()) {
        BigRat q = a.back() / lb;
        size_t shift = a.size() - 1 - db;
        for (size_t i = 0; i <= db; ++i) {
            a[shift + i] = a[shift + i] - q * b[i];
        }
        poly_trim(a);
    }
    return a;
}

inline BigRat poly_eval_rat(const RatPoly& p, const BigRat& x) {
    BigRat acc(0);
    for (size_t i = p.size(); i-- > 0;) {
        acc = acc * x + p[i];
    }
    return acc;
}

inline RatBox poly_eval_box(const RatPoly& p, const RatBox& x) {
    RatBox acc(BigRat(0));
    for (size_t i = p.size(); i-- > 0;) {
        acc = acc * x + RatBox(p[i]);
    }
    return acc;
}

inline int sturm_variations(const std::vector<int64_t>& p_int, const BigRat& x) {
    RatPoly p;
    p.reserve(p_int.size());
    for (int64_t c : p_int) p.emplace_back(c);
    RatPoly dp;
    for (size_t i = 1; i < p_int.size(); ++i) {
        dp.push_back(BigRat(static_cast<int64_t>(i)) * BigRat(p_int[i]));
    }
    poly_trim(p);
    poly_trim(dp);
    std::vector<RatPoly> seq = {p, dp};
    while (seq.back().size() > 1) {
        RatPoly r = poly_rem(seq[seq.size() - 2], seq.back());
        if (r.empty()) break;
        for (auto& c : r) c = -c;
        seq.push_back(std::move(r));
    }
    verify_check(seq.back().size() == 1, "polynomial not square-free in Sturm check");
    std::vector<int> signs;
    for (const auto& poly : seq) {
        BigRat v = poly_eval_rat(poly, x);
        if (!v.is_zero()) signs.push_back(v.sign());
    }
    int changes = 0;
    for (size_t i = 0; i + 1 < signs.size(); ++i) {
        if (signs[i] != signs[i + 1]) ++changes;
    }
    return changes;
}

inline void check_quartic_irreducible_mod5(const std::vector<int64_t>& p_int) {
    verify_check(p_int.size() == 5 && ((p_int[4] % 5 + 5) % 5) != 0, "quartic leading coeff mod 5");
    auto mod5 = [](int64_t v) -> int {
        int r = static_cast<int>(v % 5);
        return r < 0 ? r + 5 : r;
    };
    for (int x = 0; x < 5; ++x) {
        int val = 0;
        int xp = 1;
        for (size_t i = 0; i < 5; ++i) {
            val = (val + mod5(p_int[i]) * xp) % 5;
            xp = (xp * x) % 5;
        }
        verify_check(val != 0, "quartic has linear root mod 5");
    }
    int lc = mod5(p_int[4]);
    int inv_lc = 1;
    while ((lc * inv_lc) % 5 != 1) ++inv_lc;
    int monic[5];
    for (int i = 0; i < 5; ++i) monic[i] = (mod5(p_int[i]) * inv_lc) % 5;
    for (int a = 0; a < 5; ++a) {
        for (int b = 0; b < 5; ++b) {
            int rem[5] = {monic[0], monic[1], monic[2], monic[3], monic[4]};
            for (int shift : {2, 1, 0}) {
                int q = rem[shift + 2];
                rem[shift + 2] = 0;
                rem[shift + 1] = (rem[shift + 1] - q * a % 5 + 5) % 5;
                rem[shift] = (rem[shift] - q * b % 5 + 5) % 5;
            }
            verify_check(rem[0] != 0 || rem[1] != 0, "quartic divisible by quadratic mod 5");
        }
    }
}

}  // namespace p103
