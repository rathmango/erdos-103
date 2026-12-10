/**
 * verify_exact_cert_streaming.cpp — Standalone C++20 + OpenMP + zlib Streaming Layer-1
 * Exact Certificate Verifier (< 50 MiB RSS, Zero Float Proof Trust, Zero UBSan Errors)
 *
 * Target Problem Sizes: `n = 10`, `n = 12`, `n = 13` (Erdos Problems #99 and #103)
 *
 * Enforces all 4 Mathematical Soundness & Completeness Locks:
 *   - Lock 1: Normalization-by-diam(A) reduction, grid coverage, cell exclusivity,
 *             and exact integer cutoff L_n = floor(U_n^2 / z_n*).
 *   - Lock 2: Exact full-orbit V_4 `min_lex` canonical root regeneration from scratch
 *             (including independent exact-integer 2-sweep FBBT on all 1,133,982
 *             4x9 canonical 11-cliques for n = 13 -> 132,528 surviving roots).
 *   - Lock 3: Single-root square-root-free frame congruence (`h(n) = 1`):
 *             * n = 12: exact Q(sqrt(3)) algebra & complex-product frame derivation.
 *             * n = 10: exact rational 17x17 Krawczyk contraction on Frame 0 +
 *                       square-root-free quadratic rigid frame propagation +
 *                       Rabin mod 5 irreducibility + Sturm + Kronecker RUR proof in Q[z]/(P_10).
 *             * n = 13: exact rational 7x7 Eisenstein Krawczyk + 25-active-edge polynomial span +
 *                       Q_0^sym outward Frame-0 mapping + 23x23 Frame-0 Krawczyk (Q_0^sym subset Q_0*) +
 *                       square-root-free quadratic rigid frame propagation from Q_0^sym +
 *                       Rabin mod 23 irreducibility + Sturm + Kronecker RUR proof in Q[z]/(P_13).
 *             Plus min_active_degree(S_n*) >= 3 (z_0 = 0) for Active-Degree-0 Monotonicity.
 *   - Lock 4: Exact interval-tolerant Lemma 3.1 (`qf in {8, 2, 0}`) over Q_f* +
 *             outward transformed Q_f* endpoint containment on every local leaf `"L"`
 *             with explicit `(frame_id, v4_op, perm pi)` bijection checked in int64_t
 *             prior to narrowing.
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>
#include <zlib.h>

#if defined(_OPENMP)
#include <omp.h>
#endif

#include "../gpu_certified/cpp/exact_bigint.hpp"
#include "../gpu_certified/cpp/exact_kernel.hpp"
#include "../gpu_certified/cpp/highs_solver.hpp"
#include "../gpu_certified/cpp/json_arena.hpp"
#include "../gpu_certified/phase0/g1_int128_common.hpp"

namespace spec008 {

using Clock = std::chrono::steady_clock;
using p103::abs128;
using p103::add128;
using p103::BigInt;
using p103::BigRat;
using p103::BigUInt;
using p103::BoxState;
using p103::CertNode;
using p103::CertOp;
using p103::ConeCert;
using p103::FarkasPair;
using p103::floor_midpoint;
using p103::get_peak_rss_mib;
using p103::HighsFarkasSolver;
using p103::i128;
using p103::JKind;
using p103::JKV;
using p103::JNode;
using p103::JsonArena;
using p103::JsonByteStream;
using p103::MAX_N;
using p103::MemJsonCursor;
using p103::mul128;
using p103::poly_add;
using p103::poly_eval_box;
using p103::poly_eval_rat;
using p103::poly_mul;
using p103::poly_rem;
using p103::poly_trim;
using p103::possible_box;
using p103::ProofTreeArena;
using p103::PtBox;
using p103::RatBox;
using p103::RatPoly;
using p103::Seg;
using p103::SplitChoice;
using p103::sturm_variations;
using p103::sub128;
using p103::TreeCounts;
using p103::u128;
using p103::verify_check;
using p103::verify_cone_exact;
using p103::verify_farkas_exact;
using p103::VerifyError;

inline double elapsed_sec(Clock::time_point t0, Clock::time_point t1) {
    return std::chrono::duration<double>(t1 - t0).count();
}

// 100% pure-integer verified floor(sqrt(x)) & ceil(sqrt(x)) (ZERO floating-point seed!)
inline int64_t pure_int_isqrt64(int64_t x) {
    if (x <= 0) return 0;
    uint64_t r = erdos103::g1::isqrt64_exact(static_cast<uint64_t>(x));
    return static_cast<int64_t>(r);
}

inline int64_t pure_int_ceil_isqrt64(int64_t x) {
    if (x <= 0) return 0;
    return pure_int_isqrt64(x - 1) + 1;
}

inline Seg narrow_axis_pure_int(const Seg& interval, const Seg& other,
                                int64_t min_o, int64_t max_o,
                                int64_t lo, int64_t hi) {
    const int64_t a = interval.lo;
    const int64_t b = interval.hi;
    const int64_t c = other.lo;
    const int64_t d = other.hi;
    const i128 rem_hi_128 = sub128(static_cast<i128>(hi), mul128(min_o, min_o));
    if (rem_hi_128 < 0) {
        return Seg{1, 0};
    }
    verify_check(rem_hi_128 <= static_cast<i128>(INT64_MAX), "rem_hi exceeds int64_t");
    const int64_t upper = pure_int_ceil_isqrt64(static_cast<int64_t>(rem_hi_128));
    int64_t u = (a >= c - upper) ? a : (c - upper);
    int64_t v = (b <= d + upper) ? b : (d + upper);
    const i128 z_128 = sub128(static_cast<i128>(lo), mul128(max_o, max_o));
    if (z_128 > 0) {
        verify_check(z_128 <= static_cast<i128>(INT64_MAX), "z_128 exceeds int64_t");
        const int64_t lower = pure_int_isqrt64(static_cast<int64_t>(z_128));
        if (b - c < lower && d - lower < v) {
            v = d - lower;
        }
        if (d - a < lower && c + lower > u) {
            u = c + lower;
        }
    }
    return Seg{u, v};
}

inline bool propagate_exact_pure_int(const BoxState& in, int64_t lo, int64_t hi, BoxState& out) {
    out = in;
    const int n = out.n;
    const i128 lo128 = static_cast<i128>(lo);
    const i128 hi128 = static_cast<i128>(hi);
    for (int sweep = 0; sweep < 5; ++sweep) {
        bool changed = false;
        for (int i = 1; i < n; ++i) {
            for (int j = 0; j < i; ++j) {
                const Seg px = out.pts[i].x;
                const Seg py = out.pts[i].y;
                const Seg qx = out.pts[j].x;
                const Seg qy = out.pts[j].y;

                const int64_t nx = p103::gap_seg(px, qx);
                const int64_t ny = p103::gap_seg(py, qy);
                if (add128(mul128(nx, nx), mul128(ny, ny)) > hi128) {
                    return false;
                }
                const int64_t fx = p103::reach_seg(px, qx);
                const int64_t fy = p103::reach_seg(py, qy);
                if (add128(mul128(fx, fx), mul128(fy, fy)) < lo128) {
                    return false;
                }

                const Seg npx = narrow_axis_pure_int(px, qx, ny, fy, lo, hi);
                if (npx.lo > npx.hi) return false;
                const Seg npy = narrow_axis_pure_int(py, qy, nx, fx, lo, hi);
                if (npy.lo > npy.hi) return false;
                const Seg nqx = narrow_axis_pure_int(qx, px, ny, fy, lo, hi);
                if (nqx.lo > nqx.hi) return false;
                const Seg nqy = narrow_axis_pure_int(qy, py, nx, fx, lo, hi);
                if (nqy.lo > nqy.hi) return false;

                if (npx != px || npy != py) {
                    out.pts[i].x = npx;
                    out.pts[i].y = npy;
                    changed = true;
                }
                if (nqx != qx || nqy != qy) {
                    out.pts[j].x = nqx;
                    out.pts[j].y = nqy;
                    changed = true;
                }
            }
        }
        if (!changed) break;
    }
    return true;
}

// ---------------------------------------------------------------------------
// 1. Strict JSON Cleanliness & Canonical Rational Parsing (Zero Float Trust!)
// ---------------------------------------------------------------------------

inline void validate_strict_canonical_int_token(std::string_view s) {
    verify_check(!s.empty(), "Empty integer token");
    size_t pos = 0;
    if (s[0] == '-') {
        ++pos;
        verify_check(pos < s.size(), "Lone minus in integer token");
        verify_check(s[pos] != '0', "Negative zero '-0' forbidden in canonical integer token");
    }
    if (s[pos] == '0') {
        verify_check(pos + 1 == s.size(), "Leading zero in integer token");
        return;
    }
    verify_check(s[pos] >= '1' && s[pos] <= '9', "Invalid leading digit in integer token");
    for (size_t i = pos; i < s.size(); ++i) {
        verify_check(s[i] >= '0' && s[i] <= '9', "Non-digit in canonical integer token");
    }
}

inline BigRat strict_parse_rat(std::string_view s) {
    verify_check(!s.empty(), "Empty rational string");
    for (char c : s) {
        verify_check(c != '.' && c != 'e' && c != 'E' && c != '+' && c != ' ',
                     "Decimal/float/non-canonical char forbidden in exact rational string");
    }
    auto slash = s.find('/');
    if (slash == std::string_view::npos) {
        validate_strict_canonical_int_token(s);
        return BigRat(BigInt::from_str(s), BigUInt(1));
    }
    std::string_view num_sv = s.substr(0, slash);
    std::string_view den_sv = s.substr(slash + 1);
    verify_check(den_sv.find('/') == std::string_view::npos, "Multiple '/' in rational string");
    validate_strict_canonical_int_token(num_sv);
    verify_check(!den_sv.empty() && den_sv[0] >= '1' && den_sv[0] <= '9',
                 "Rational denominator must be positive canonical integer without leading zero");
    for (char c : den_sv) {
        verify_check(c >= '0' && c <= '9', "Non-digit in rational denominator");
    }
    return BigRat(BigInt::from_str(num_sv), BigUInt::from_dec(den_sv));
}

inline BigRat req_strict_rat(const JsonArena& ja, uint32_t node_id) {
    verify_check(ja.at(node_id).kind == JKind::Str,
                 "Exact rational value must be encoded as canonical JSON string \"num/den\"");
    return strict_parse_rat(ja.as_str(node_id));
}

inline int checked_narrow_int(int64_t v, int64_t lo_inc, int64_t hi_excl, const char* err_msg) {
    verify_check(lo_inc <= v && v < hi_excl, err_msg);
    return static_cast<int>(v);
}

inline void strict_validate_json_arena_clean(const JsonArena& ja) {
    for (const JNode& nd : ja.nodes) {
        if (nd.kind == JKind::RawNum) {
            std::string_view tok = ja.span_to_sv(nd.u.off, nd.len);
            for (char c : tok) {
                verify_check(c != '.' && c != 'e' && c != 'E',
                             "JSON floating-point number forbidden in exact certificate");
            }
            validate_strict_canonical_int_token(tok);
        } else if (nd.kind == JKind::Null) {
            throw VerifyError("JSON null literal forbidden in exact certificate");
        } else if (nd.kind == JKind::Bool) {
            throw VerifyError("JSON boolean literal forbidden in exact certificate");
        } else if (nd.kind == JKind::Obj) {
            // Strict duplicate-key rejection on every JSON object
            if (nd.len <= 16) {
                for (uint32_t i = 0; i < nd.len; ++i) {
                    const JKV& ki = ja.obj_items[nd.u.off + i];
                    std::string_view si = ja.span_to_sv(ki.key_off, ki.key_len);
                    for (uint32_t j = i + 1; j < nd.len; ++j) {
                        const JKV& kj = ja.obj_items[nd.u.off + j];
                        verify_check(si != ja.span_to_sv(kj.key_off, kj.key_len),
                                     "Duplicate key in JSON object: " + std::string(si));
                    }
                }
            } else {
                std::vector<std::string_view> keys;
                keys.reserve(nd.len);
                for (uint32_t i = 0; i < nd.len; ++i) {
                    const JKV& ki = ja.obj_items[nd.u.off + i];
                    keys.push_back(ja.span_to_sv(ki.key_off, ki.key_len));
                }
                std::sort(keys.begin(), keys.end());
                for (size_t i = 1; i < keys.size(); ++i) {
                    verify_check(keys[i - 1] != keys[i],
                                 "Duplicate key in JSON object: " + std::string(keys[i]));
                }
            }
        }
    }
}

inline int64_t floor_bigrat_i64(const BigRat& q) {
    if (q.is_zero()) return 0;
    auto [quo, rem] = BigUInt::divmod(q.num.mag, q.den);
    verify_check(quo.limbs.size() <= 2, "BigRat quotient exceeds 64-bit range");
    uint64_t mag_u64 = 0;
    if (!quo.limbs.empty()) mag_u64 |= static_cast<uint64_t>(quo.limbs[0]);
    if (quo.limbs.size() > 1) mag_u64 |= (static_cast<uint64_t>(quo.limbs[1]) << 32);
    verify_check(mag_u64 <= static_cast<uint64_t>(INT64_MAX), "BigRat quotient exceeds INT64_MAX");
    int64_t mag64 = static_cast<int64_t>(mag_u64);
    if (q.num.sign > 0) return mag64;
    return rem.is_zero() ? (-mag64) : (-mag64 - 1);
}

inline int64_t ceil_bigrat_i64(const BigRat& q) {
    return -floor_bigrat_i64(-q);
}

inline BigRat max_abs_ratbox(const RatBox& rb) {
    BigRat a = rb.lo.abs_val();
    BigRat b = rb.hi.abs_val();
    return (a < b) ? b : a;
}

// ---------------------------------------------------------------------------
// 2. Exact Field Q(sqrt(3)) & Rabin Modular Irreducibility Over F_p[z]
// ---------------------------------------------------------------------------

struct Q3 {
    BigRat a;
    BigRat b;  // represents a + b * sqrt(3)

    Q3() = default;
    explicit Q3(BigRat a_in) : a(std::move(a_in)), b(0) {}
    Q3(BigRat a_in, BigRat b_in) : a(std::move(a_in)), b(std::move(b_in)) {}

    bool operator==(const Q3& o) const { return a == o.a && b == o.b; }
    bool operator!=(const Q3& o) const { return !(*this == o); }

    Q3 operator+(const Q3& o) const { return Q3(a + o.a, b + o.b); }
    Q3 operator-(const Q3& o) const { return Q3(a - o.a, b - o.b); }
    Q3 operator-() const { return Q3(-a, -b); }

    Q3 operator*(const Q3& o) const {
        return Q3(a * o.a + BigRat(3) * b * o.b, a * o.b + b * o.a);
    }

    Q3 inv() const {
        BigRat norm = a * a - BigRat(3) * b * b;
        verify_check(!norm.is_zero(), "Q(sqrt(3)) division by zero");
        return Q3(a / norm, (-b) / norm);
    }

    Q3 operator/(const Q3& o) const { return (*this) * o.inv(); }

    RatBox to_ratbox(const RatBox& s3_box) const {
        return RatBox(a) + RatBox(b) * s3_box;
    }
};

inline bool is_small_prime(int64_t p) {
    if (p < 2 || p > 10000) return false;
    for (int64_t d = 2; d * d <= p; ++d) {
        if (p % d == 0) return false;
    }
    return true;
}

inline void verify_rabin_irreducible_mod_p(const std::vector<int64_t>& poly_int, int64_t p64) {
    verify_check(poly_int.size() >= 2, "Polynomial degree must be >= 1");
    verify_check(poly_int.back() == 1, "Minimal polynomial must be monic");
    verify_check(poly_int.front() != 0, "Minimal polynomial constant term cannot be 0");
    verify_check(is_small_prime(p64), "Invalid Rabin prime p");
    const int p = static_cast<int>(p64);
    const int deg = static_cast<int>(poly_int.size()) - 1;

    auto modp = [p](int64_t v) -> int {
        int r = static_cast<int>(v % p);
        return (r < 0) ? (r + p) : r;
    };
    auto trim_p = [](std::vector<int>& a) {
        while (!a.empty() && a.back() == 0) a.pop_back();
    };
    auto inv_p = [p](int x) -> int {
        int a = x % p;
        if (a < 0) a += p;
        verify_check(a != 0, "Zero inverse in F_p");
        int res = 1, base = a, e = p - 2;
        while (e > 0) {
            if (e & 1) res = (res * base) % p;
            base = (base * base) % p;
            e >>= 1;
        }
        return res;
    };
    auto mul_p = [p, &trim_p](const std::vector<int>& a, const std::vector<int>& b) {
        if (a.empty() || b.empty()) return std::vector<int>{};
        std::vector<int> out(a.size() + b.size() - 1, 0);
        for (size_t i = 0; i < a.size(); ++i) {
            if (!a[i]) continue;
            for (size_t j = 0; j < b.size(); ++j) {
                out[i + j] = (out[i + j] + a[i] * b[j]) % p;
            }
        }
        trim_p(out);
        return out;
    };
    auto rem_p = [p, &trim_p, &inv_p](std::vector<int> a, std::vector<int> b) {
        trim_p(a);
        trim_p(b);
        verify_check(!b.empty(), "F_p polynomial division by zero");
        int inv_lb = inv_p(b.back());
        while (a.size() >= b.size()) {
            size_t off = a.size() - b.size();
            int c = (a.back() * inv_lb) % p;
            for (size_t i = 0; i < b.size(); ++i) {
                int sub = (c * b[i]) % p;
                a[off + i] = (a[off + i] - sub + p) % p;
            }
            trim_p(a);
        }
        return a;
    };
    auto gcd_p = [&rem_p, &inv_p](std::vector<int> a, std::vector<int> b) {
        while (!b.empty()) {
            auto r = rem_p(a, b);
            a = std::move(b);
            b = std::move(r);
        }
        if (!a.empty()) {
            int inv_lc = inv_p(a.back());
            for (int& v : a) v = (v * inv_lc) % inv_p(1);  // normalized below
        }
        return a;
    };
    auto gcd_monic = [p, &rem_p, &inv_p](std::vector<int> a, std::vector<int> b) {
        while (!b.empty()) {
            auto r = rem_p(a, b);
            a = std::move(b);
            b = std::move(r);
        }
        verify_check(!a.empty(), "Unexpected zero gcd in Rabin test");
        int inv_lc = inv_p(a.back());
        for (int& v : a) v = (v * inv_lc) % p;
        return a;
    };

    std::vector<int> f_mod(poly_int.size());
    for (size_t i = 0; i < poly_int.size(); ++i) f_mod[i] = modp(poly_int[i]);
    trim_p(f_mod);
    verify_check(static_cast<int>(f_mod.size()) - 1 == deg && f_mod.back() == 1,
                 "Leading term vanished mod p");

    auto frob_step = [&](const std::vector<int>& g) {
        std::vector<int> res = {1};
        std::vector<int> cur = g;
        int e = p;
        while (e > 0) {
            if (e & 1) res = rem_p(mul_p(res, cur), f_mod);
            e >>= 1;
            if (e > 0) cur = rem_p(mul_p(cur, cur), f_mod);
        }
        return res;
    };

    std::vector<int> prime_divs;
    int tmp = deg;
    for (int d = 2; d * d <= tmp; ++d) {
        if (tmp % d == 0) {
            prime_divs.push_back(d);
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) prime_divs.push_back(tmp);

    std::set<int> check_steps;
    for (int q : prime_divs) check_steps.insert(deg / q);

    const std::vector<int> x_poly = {0, 1};
    std::vector<int> cur = rem_p(x_poly, f_mod);
    for (int step = 1; step <= deg; ++step) {
        cur = frob_step(cur);
        if (check_steps.count(step)) {
            std::vector<int> diff = cur;
            if (diff.size() < 2) diff.resize(2, 0);
            diff[1] = (diff[1] - 1 + p) % p;
            trim_p(diff);
            verify_check(!diff.empty(), "Frobenius x^(p^(deg/q)) == x mod f (reducible)");
            auto g = gcd_monic(f_mod, diff);
            verify_check(g.size() == 1 && g[0] == 1,
                         "Rabin gcd(f, x^(p^(deg/q)) - x) != 1 over F_p");
        }
    }
    verify_check(cur == x_poly, "Rabin Frobenius x^(p^deg) != x mod f over F_p");
    (void)gcd_p;
}

// ---------------------------------------------------------------------------
// 3. Lock 3 Exact Krawczyk, Eisenstein Polynomial Span, & Kronecker RUR Verifiers
// ---------------------------------------------------------------------------

struct ActiveEdge {
    int i = 0;
    int j = 0;
    int kind = 1;  // 1 = unit, 2 = diam
};

// Exact multivariate quadratic polynomial in (1, x_1, ..., x_d) indexed by 0 <= t <= s <= d
using MultiQuad = std::map<std::pair<int, int>, BigRat>;

inline MultiQuad build_eisenstein_quad(
    const std::vector<std::vector<BigRat>>& forms,
    int i,
    int j,
    int kind,
    int d
) {
    std::vector<BigRat> du(static_cast<size_t>(d), BigRat(0));
    std::vector<BigRat> dv(static_cast<size_t>(d), BigRat(0));
    for (int k = 0; k < d; ++k) {
        du[static_cast<size_t>(k)] = forms[static_cast<size_t>(2 * i)][static_cast<size_t>(k)] -
                                     forms[static_cast<size_t>(2 * j)][static_cast<size_t>(k)];
        dv[static_cast<size_t>(k)] = forms[static_cast<size_t>(2 * i + 1)][static_cast<size_t>(k)] -
                                     forms[static_cast<size_t>(2 * j + 1)][static_cast<size_t>(k)];
    }
    MultiQuad poly;
    for (int s = 0; s < d; ++s) {
        BigRat diag = du[s] * du[s] + du[s] * dv[s] + dv[s] * dv[s];
        if (!diag.is_zero()) poly[{s, s}] = diag;
        for (int t = 0; t < s; ++t) {
            BigRat cross = BigRat(2) * du[t] * du[s] + du[t] * dv[s] +
                           du[s] * dv[t] + BigRat(2) * dv[t] * dv[s];
            if (!cross.is_zero()) poly[{t, s}] = cross;
        }
    }
    if (kind == 1) {
        BigRat c0 = poly[{0, 0}] - BigRat(1);
        if (c0.is_zero()) poly.erase({0, 0});
        else poly[{0, 0}] = c0;
    } else {
        BigRat cz = poly[{0, d}] - BigRat(1);
        if (cz.is_zero()) poly.erase({0, d});
        else poly[{0, d}] = cz;
    }
    return poly;
}

inline void verify_all_edges_in_eisenstein_span(
    const std::vector<std::vector<BigRat>>& forms,
    const std::vector<ActiveEdge>& eqs,
    const std::vector<ActiveEdge>& all_edges,
    int d
) {
    std::map<std::pair<int, int>, MultiQuad> basis;
    auto reduce_poly = [&](MultiQuad p) -> MultiQuad {
        while (!p.empty()) {
            auto piv = p.rbegin()->first;
            auto it = basis.find(piv);
            if (it == basis.end()) break;
            BigRat c = p.rbegin()->second;
            for (const auto& [term, coeff] : it->second) {
                BigRat nv = p[term] - c * coeff;
                if (nv.is_zero()) p.erase(term);
                else p[term] = std::move(nv);
            }
        }
        return p;
    };

    for (const auto& eq : eqs) {
        MultiQuad red = reduce_poly(build_eisenstein_quad(forms, eq.i, eq.j, eq.kind, d));
        verify_check(!red.empty(), "Redundant equation in 7x7 Eisenstein system");
        auto piv = red.rbegin()->first;
        BigRat lc = red.rbegin()->second;
        for (auto& [k, v] : red) v = v / lc;
        basis[piv] = std::move(red);
    }

    for (const auto& ed : all_edges) {
        MultiQuad red = reduce_poly(build_eisenstein_quad(forms, ed.i, ed.j, ed.kind, d));
        verify_check(red.empty(),
                     "Active edge (" + std::to_string(ed.i) + "," + std::to_string(ed.j) +
                     ") failed exact polynomial reduction to 7x7 Eisenstein equations");
    }
}

// Verifies K(Q) := c - Y * F(c) + (I - Y * J(Q)) * [-r, r]^dim subset int(Q)
// and ||I - Y * J(Q)||_inf < 1 in pure BigRat / RatBox arithmetic.
inline void verify_krawczyk_linear_step(
    int dim,
    const BigRat& radius,
    int64_t Y_scale,
    const std::vector<std::vector<int64_t>>& Y_int,
    const std::vector<BigRat>& F_c,
    const std::vector<std::vector<RatBox>>& J_Q
) {
    verify_check(dim > 0 && radius > BigRat(0) && Y_scale > 0, "Invalid Krawczyk dimension/radius/Y_scale");
    verify_check(static_cast<int>(Y_int.size()) == dim &&
                 static_cast<int>(F_c.size()) == dim &&
                 static_cast<int>(J_Q.size()) == dim,
                 "Krawczyk matrix/vector size mismatch");

    const BigRat inv_scale(1, Y_scale);
    const RatBox inv_scale_box(inv_scale);
    BigRat max_norm_M(0);

    for (int a = 0; a < dim; ++a) {
        verify_check(static_cast<int>(Y_int[a].size()) == dim, "Krawczyk Y row len != dim");
        // (Y * F(c))_a
        BigRat yfc_num(0);
        for (int t = 0; t < dim; ++t) {
            int64_t y_at = Y_int[a][t];
            if (y_at != 0 && !F_c[t].is_zero()) {
                yfc_num = yfc_num + BigRat(y_at) * F_c[t];
            }
        }
        BigRat yfc_abs = (yfc_num * inv_scale).abs_val();

        // Row a of M = I - Y * J(Q)
        BigRat row_sum(0);
        for (int b = 0; b < dim; ++b) {
            RatBox sum_yj(BigRat(0));
            for (int t = 0; t < dim; ++t) {
                int64_t y_at = Y_int[a][t];
                if (y_at == 0) continue;
                const RatBox& j_tb = J_Q[t][b];
                if (j_tb.lo.is_zero() && j_tb.hi.is_zero()) continue;
                sum_yj = sum_yj + RatBox(BigRat(y_at)) * j_tb;
            }
            RatBox m_ab = (a == b ? RatBox(BigRat(1)) : RatBox(BigRat(0))) - (sum_yj * inv_scale_box);
            row_sum = row_sum + max_abs_ratbox(m_ab);
        }
        verify_check(row_sum < BigRat(1), "Krawczyk ||I - Y J(Q)||_inf >= 1");
        verify_check(yfc_abs + radius * row_sum < radius,
                     "Krawczyk contraction K(Q) subset int(Q) failed at row " + std::to_string(a));
        if (max_norm_M < row_sum) max_norm_M = row_sum;
    }
}

struct Frame0KrawczykResult {
    int anchor_a = 0;
    int anchor_b = 0;
    std::vector<int> moving_vertices;
    std::vector<std::pair<RatBox, RatBox>> Q0_pts;  // length n
    RatBox u_box;
};

inline Frame0KrawczykResult verify_frame0_cartesian_krawczyk(
    const JsonArena& ja,
    uint32_t fk_obj,
    int n,
    std::pair<int, int> expected_anchor0,
    const std::set<std::tuple<int, int, int>>& all_active_set,
    const BigRat& max_allowed_radius
) {
    uint32_t anc_arr = ja.req_key(fk_obj, "anchor");
    verify_check(ja.arr_size(anc_arr) == 2, "frame0_krawczyk anchor len != 2");
    int a0 = checked_narrow_int(ja.as_int64(ja.arr_elem(anc_arr, 0)), 0, n, "anchor a0 out of range");
    int b0 = checked_narrow_int(ja.as_int64(ja.arr_elem(anc_arr, 1)), 0, n, "anchor b0 out of range");
    verify_check(std::make_pair(a0, b0) == expected_anchor0, "frame0_krawczyk anchor != diam_edges[0]");

    const int k_free = n - 2;
    const int dim = 2 * k_free + 1;

    uint32_t mov_arr = ja.req_key(fk_obj, "moving_vertices");
    verify_check(static_cast<int>(ja.arr_size(mov_arr)) == k_free, "moving_vertices len != n - 2");
    std::vector<int> expected_mov;
    for (int i = 0; i < n; ++i) {
        if (i != a0 && i != b0) expected_mov.push_back(i);
    }
    std::vector<int> mov(static_cast<size_t>(k_free));
    std::vector<int> mpos(static_cast<size_t>(n), -1);
    for (int t = 0; t < k_free; ++t) {
        mov[t] = checked_narrow_int(ja.as_int64(ja.arr_elem(mov_arr, static_cast<uint32_t>(t))),
                                    0, n, "moving_vertex out of range");
        mpos[mov[t]] = t;
    }
    verify_check(mov == expected_mov, "moving_vertices must be sorted {0..n-1} \\ {a0, b0}");

    uint32_t eq_arr = ja.req_key(fk_obj, "equations");
    verify_check(static_cast<int>(ja.arr_size(eq_arr)) == dim, "frame0_krawczyk equations len != 2k + 1");
    std::vector<ActiveEdge> eqs;
    eqs.reserve(static_cast<size_t>(dim));
    std::set<std::pair<int, int>> seen_eq_pairs;
    for (int r = 0; r < dim; ++r) {
        uint32_t e = ja.arr_elem(eq_arr, static_cast<uint32_t>(r));
        verify_check(ja.arr_size(e) == 3, "equation triple len != 3");
        int ei = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 0)), 0, n, "eq i out of range");
        int ej = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 1)), 0, n, "eq j out of range");
        int ek = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 2)), 1, 3, "eq kind out of range");
        verify_check(ei < ej && !(ei == a0 && ej == b0), "invalid or anchor pair in frame0 equations");
        verify_check(all_active_set.count({ei, ej, ek}) > 0, "frame0 equation not in active edge set");
        verify_check(seen_eq_pairs.insert({ei, ej}).second, "duplicate pair in frame0 equations");
        eqs.push_back(ActiveEdge{ei, ej, ek});
    }

    uint32_t c_arr = ja.req_key(fk_obj, "center");
    verify_check(static_cast<int>(ja.arr_size(c_arr)) == dim, "frame0 center len != 2k + 1");
    std::vector<BigRat> center(static_cast<size_t>(dim));
    for (int m = 0; m < dim; ++m) {
        center[m] = req_strict_rat(ja, ja.arr_elem(c_arr, static_cast<uint32_t>(m)));
    }
    BigRat radius = req_strict_rat(ja, ja.req_key(fk_obj, "radius"));
    verify_check(radius > BigRat(0) && radius <= max_allowed_radius,
                 "frame0_krawczyk radius out of certified range");

    int64_t Y_scale = ja.as_int64(ja.req_key(fk_obj, "Y_scale"));
    verify_check(Y_scale > 0, "frame0_krawczyk Y_scale must be > 0");
    uint32_t y_arr = ja.req_key(fk_obj, "Y_int");
    verify_check(static_cast<int>(ja.arr_size(y_arr)) == dim, "Y_int rows != dim");
    std::vector<std::vector<int64_t>> Y_int(static_cast<size_t>(dim), std::vector<int64_t>(static_cast<size_t>(dim)));
    for (int r = 0; r < dim; ++r) {
        uint32_t row_id = ja.arr_elem(y_arr, static_cast<uint32_t>(r));
        verify_check(static_cast<int>(ja.arr_size(row_id)) == dim, "Y_int cols != dim");
        for (int c = 0; c < dim; ++c) {
            Y_int[r][c] = ja.as_int64(ja.arr_elem(row_id, static_cast<uint32_t>(c)));
        }
    }

    // Build center point coordinates & Q0 interval point coordinates
    std::vector<std::pair<BigRat, BigRat>> c_pts(static_cast<size_t>(n), {BigRat(0), BigRat(0)});
    c_pts[a0] = {BigRat(0), BigRat(0)};
    c_pts[b0] = {BigRat(1), BigRat(0)};

    std::vector<std::pair<RatBox, RatBox>> Q0_pts(static_cast<size_t>(n),
                                                  {RatBox(BigRat(0)), RatBox(BigRat(0))});
    Q0_pts[a0] = {RatBox(BigRat(0)), RatBox(BigRat(0))};
    Q0_pts[b0] = {RatBox(BigRat(1)), RatBox(BigRat(0))};

    for (int t = 0; t < k_free; ++t) {
        int v = mov[t];
        const BigRat& cx = center[2 * t];
        const BigRat& cy = center[2 * t + 1];
        c_pts[v] = {cx, cy};
        Q0_pts[v] = {RatBox(cx - radius, cx + radius), RatBox(cy - radius, cy + radius)};
    }
    const BigRat& u_c = center[2 * k_free];
    RatBox u_box(u_c - radius, u_c + radius);
    verify_check(u_box.lo > BigRat(0) && u_box.hi < BigRat(1), "u_box must lie strictly inside (0, 1)");

    // Evaluate F(center) and interval Jacobian J(Q0)
    std::vector<BigRat> F_c(static_cast<size_t>(dim));
    std::vector<std::vector<RatBox>> J_Q(static_cast<size_t>(dim),
                                         std::vector<RatBox>(static_cast<size_t>(dim), RatBox(BigRat(0))));
    const RatBox two_rb(BigRat(2));
    const RatBox neg_two_rb(BigRat(-2));

    for (int r = 0; r < dim; ++r) {
        const auto& eq = eqs[r];
        BigRat cdx = c_pts[eq.i].first - c_pts[eq.j].first;
        BigRat cdy = c_pts[eq.i].second - c_pts[eq.j].second;
        BigRat target = (eq.kind == 1) ? u_c : BigRat(1);
        F_c[r] = (cdx * cdx + cdy * cdy) - target;

        RatBox qdx = Q0_pts[eq.i].first - Q0_pts[eq.j].first;
        RatBox qdy = Q0_pts[eq.i].second - Q0_pts[eq.j].second;
        int pi = mpos[eq.i];
        int pj = mpos[eq.j];
        if (pi >= 0) {
            J_Q[r][2 * pi] = two_rb * qdx;
            J_Q[r][2 * pi + 1] = two_rb * qdy;
        }
        if (pj >= 0) {
            J_Q[r][2 * pj] = neg_two_rb * qdx;
            J_Q[r][2 * pj + 1] = neg_two_rb * qdy;
        }
        if (eq.kind == 1) {
            J_Q[r][2 * k_free] = RatBox(BigRat(-1));
        }
    }

    verify_krawczyk_linear_step(dim, radius, Y_scale, Y_int, F_c, J_Q);

    // Check all inactive pairs strictly inside (u_box.hi, 1) across ALL of Q0_pts
    std::set<std::pair<int, int>> active_pairs;
    for (const auto& [ei, ej, ek] : all_active_set) {
        (void)ek;
        active_pairs.insert({ei, ej});
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (active_pairs.count({i, j})) continue;
            RatBox dx = Q0_pts[i].first - Q0_pts[j].first;
            RatBox dy = Q0_pts[i].second - Q0_pts[j].second;
            RatBox d2 = dx.square() + dy.square();
            verify_check(d2.lo > u_box.hi && d2.hi < BigRat(1),
                         "Inactive pair not strictly in (u, 1) on Frame 0 Krawczyk box");
        }
    }

    return Frame0KrawczykResult{a0, b0, std::move(mov), std::move(Q0_pts), std::move(u_box)};
}

// Square-root-free quadratic rigid propagation from Frame 0 box Q0_pts onto frame (a_f, b_f)
inline std::vector<std::pair<RatBox, RatBox>> propagate_frame_quadratic_from_frame0(
    const std::vector<std::pair<RatBox, RatBox>>& Q0_pts,
    int f_idx,
    int a_f,
    int b_f
) {
    const int n = static_cast<int>(Q0_pts.size());
    if (f_idx == 0) {
        verify_check(Q0_pts[a_f].first.lo == BigRat(0) && Q0_pts[a_f].first.hi == BigRat(0) &&
                     Q0_pts[a_f].second.lo == BigRat(0) && Q0_pts[a_f].second.hi == BigRat(0) &&
                     Q0_pts[b_f].first.lo == BigRat(1) && Q0_pts[b_f].first.hi == BigRat(1) &&
                     Q0_pts[b_f].second.lo == BigRat(0) && Q0_pts[b_f].second.hi == BigRat(0),
                     "Frame 0 anchor boxes must be exact (0,0) and (1,0)");
        return Q0_pts;
    }
    RatBox dvx = Q0_pts[b_f].first - Q0_pts[a_f].first;
    RatBox dvy = Q0_pts[b_f].second - Q0_pts[a_f].second;
    RatBox norm2 = dvx.square() + dvy.square();
    verify_check(norm2.lo <= BigRat(1) && BigRat(1) <= norm2.hi,
                 "Quadratic frame propagation unit-vector norm^2 enclosure failed");

    std::vector<std::pair<RatBox, RatBox>> Qf(static_cast<size_t>(n));
    Qf[a_f] = {RatBox(BigRat(0)), RatBox(BigRat(0))};
    Qf[b_f] = {RatBox(BigRat(1)), RatBox(BigRat(0))};
    for (int k = 0; k < n; ++k) {
        if (k == a_f || k == b_f) continue;
        RatBox dx = Q0_pts[k].first - Q0_pts[a_f].first;
        RatBox dy = Q0_pts[k].second - Q0_pts[a_f].second;
        Qf[k] = {dx * dvx + dy * dvy, dy * dvx - dx * dvy};
    }
    return Qf;
}

// Verifies Kronecker RUR exact algebraic witness in Q[z]/(P_n(z)) and containment inside Q0_target
inline void verify_kronecker_rur_witness(
    const JsonArena& ja,
    uint32_t rur_obj,
    int n,
    const std::vector<int64_t>& p_int,
    const RatBox& z_outer_box,
    const std::vector<ActiveEdge>& all_edges,
    std::pair<int, int> anchor0,
    const std::vector<std::pair<RatBox, RatBox>>& Q0_target,
    const RatBox& u_target
) {
    RatPoly P_rat;
    RatPoly dP_rat;
    for (size_t i = 0; i < p_int.size(); ++i) {
        P_rat.emplace_back(p_int[i]);
        if (i >= 1) {
            dP_rat.push_back(BigRat(static_cast<int64_t>(i)) * BigRat(p_int[i]));
        }
    }
    poly_trim(P_rat);
    poly_trim(dP_rat);
    RatPoly dP2_rat = poly_rem(poly_mul(dP_rat, dP_rat), P_rat);
    RatPoly dP4_rat = poly_rem(poly_mul(dP2_rat, dP2_rat), P_rat);

    int ref_v = checked_narrow_int(ja.as_int64(ja.req_key(rur_obj, "ref_vertex")),
                                   0, n, "RUR ref_vertex out of range");
    uint32_t re_arr = ja.req_key(rur_obj, "ref_edge");
    verify_check(ja.arr_size(re_arr) == 3, "RUR ref_edge len != 3");
    int rei = checked_narrow_int(ja.as_int64(ja.arr_elem(re_arr, 0)), 0, n, "RUR ref_edge i");
    int rej = checked_narrow_int(ja.as_int64(ja.arr_elem(re_arr, 1)), 0, n, "RUR ref_edge j");
    int rek = checked_narrow_int(ja.as_int64(ja.arr_elem(re_arr, 2)), 1, 3, "RUR ref_edge kind");
    int64_t y_sign64 = ja.as_int64(ja.req_key(rur_obj, "y_sign"));
    verify_check(y_sign64 == 1 || y_sign64 == -1, "RUR y_sign must be +1 or -1");

    bool found_ref_edge = false;
    for (const auto& ed : all_edges) {
        if (ed.i == rei && ed.j == rej && ed.kind == rek) {
            found_ref_edge = true;
            break;
        }
    }
    verify_check(found_ref_edge && (rei == ref_v || rej == ref_v), "Invalid RUR ref_edge");
    int base_v = (rei == ref_v) ? rej : rei;

    uint32_t zt_arr = ja.req_key(rur_obj, "z_tight_bracket");
    verify_check(ja.arr_size(zt_arr) == 2, "z_tight_bracket len != 2");
    BigRat zt_lo = req_strict_rat(ja, ja.arr_elem(zt_arr, 0));
    BigRat zt_hi = req_strict_rat(ja, ja.arr_elem(zt_arr, 1));
    verify_check(z_outer_box.lo <= zt_lo && zt_lo < zt_hi && zt_hi <= z_outer_box.hi,
                 "z_tight_bracket not inside z_bracket");
    verify_check((poly_eval_rat(P_rat, zt_lo) * poly_eval_rat(P_rat, zt_hi)).sign() < 0,
                 "P_n lacks strict sign change on z_tight_bracket");
    RatBox zt_box(zt_lo, zt_hi);

    auto parse_poly_list = [&](uint32_t arr_id) {
        verify_check(static_cast<int>(ja.arr_size(arr_id)) == n, "RUR poly list len != n");
        std::vector<RatPoly> out(static_cast<size_t>(n));
        for (int i = 0; i < n; ++i) {
            uint32_t p_arr = ja.arr_elem(arr_id, static_cast<uint32_t>(i));
            verify_check(ja.arr_size(p_arr) < P_rat.size(), "RUR numerator poly degree >= deg(P_n)");
            for (uint32_t c = 0; c < ja.arr_size(p_arr); ++c) {
                out[i].push_back(req_strict_rat(ja, ja.arr_elem(p_arr, c)));
            }
            poly_trim(out[i]);
        }
        return out;
    };
    auto NX = parse_poly_list(ja.req_key(rur_obj, "nx_polys"));
    auto NY = parse_poly_list(ja.req_key(rur_obj, "ny_polys"));

    // Verify base_v has Y == 0 (NY[base_v] == 0) and ref_v has NY[ref_v] == dP_rat (i.e. Yhat[ref_v] == 1)
    verify_check(NY[base_v].empty(), "RUR base vertex must lie on X-axis (NY == 0)");
    verify_check(NY[ref_v] == dP_rat, "RUR ref_vertex must have NY == P'(z) (Yhat == 1)");

    RatPoly dnx_ref = poly_rem(poly_add(NX[ref_v], NX[base_v], -1), P_rat);
    RatPoly target_ref = (rek == 1) ? dP2_rat : poly_rem(poly_mul(RatPoly{BigRat(0), BigRat(1)}, dP2_rat), P_rat);
    RatPoly S_num = poly_rem(poly_add(target_ref, poly_mul(dnx_ref, dnx_ref), -1), P_rat);

    // Check P'(z) != 0 and S_num(z) > 0 across z_tight_bracket
    RatBox dp_iv = poly_eval_box(dP_rat, zt_box);
    verify_check(dp_iv.lo > BigRat(0) || dp_iv.hi < BigRat(0), "P'(z) straddles 0 on z_tight_bracket");
    RatBox snum_iv = poly_eval_box(S_num, zt_box);
    verify_check(snum_iv.lo > BigRat(0), "RUR S_num(z) not strictly positive on z_tight_bracket");

    // Verify ALL active edges vanish identically modulo P_n(z) in exact Q[z]!
    const RatPoly poly_z = {BigRat(0), BigRat(1)};
    for (const auto& ed : all_edges) {
        RatPoly dnx = poly_rem(poly_add(NX[ed.i], NX[ed.j], -1), P_rat);
        RatPoly dny = poly_rem(poly_add(NY[ed.i], NY[ed.j], -1), P_rat);
        RatPoly lhs = poly_add(poly_mul(dP2_rat, poly_mul(dnx, dnx)),
                               poly_mul(S_num, poly_mul(dny, dny)), 1);
        RatPoly rhs = (ed.kind == 1) ? dP4_rat : poly_mul(poly_z, dP4_rat);
        verify_check(poly_rem(poly_add(lhs, rhs, -1), P_rat).empty(),
                     "Kronecker RUR active edge remainder nonzero mod P_n(z)");
    }

    // Evaluate RUR Cartesian coordinates over zt_box, normalize onto Frame 0, and verify Q0_alg subset Q0_target!
    RatBox abs_dp_iv = (dp_iv.lo > BigRat(0)) ? dp_iv : (-dp_iv);
    RatBox y_ref_iv = snum_iv.sqrt_outward() / abs_dp_iv;
    if (y_sign64 < 0) y_ref_iv = -y_ref_iv;

    std::vector<std::pair<RatBox, RatBox>> cart_alg(static_cast<size_t>(n));
    for (int i = 0; i < n; ++i) {
        RatBox xi = poly_eval_box(NX[i], zt_box) / dp_iv;
        RatBox yi = (poly_eval_box(NY[i], zt_box) / dp_iv) * y_ref_iv;
        cart_alg[i] = {std::move(xi), std::move(yi)};
    }
    auto [a0, b0] = anchor0;
    RatBox vx = cart_alg[b0].first - cart_alg[a0].first;
    RatBox vy = cart_alg[b0].second - cart_alg[a0].second;
    for (int k = 0; k < n; ++k) {
        if (k == a0 || k == b0) continue;
        RatBox dx = cart_alg[k].first - cart_alg[a0].first;
        RatBox dy = cart_alg[k].second - cart_alg[a0].second;
        RatBox qx = (dx * vx + dy * vy) / zt_box;
        RatBox qy = (dy * vx - dx * vy) / zt_box;
        verify_check(qx.inside(Q0_target[k].first.lo, Q0_target[k].first.hi) &&
                     qy.inside(Q0_target[k].second.lo, Q0_target[k].second.hi),
                     "Kronecker RUR Frame 0 enclosure not contained in Krawczyk box Q_0*");
    }
    RatBox u_alg = RatBox(BigRat(1)) / zt_box;
    verify_check(u_alg.inside(u_target.lo, u_target.hi),
                 "Kronecker RUR 1/z* enclosure not contained in Krawczyk u_box");
}

// ---------------------------------------------------------------------------
// 4. Lock 4 Interval-Tolerant Lemma 3.1 (`qf in {8, 2, 0}`) & Local Leaf Verifier
// ---------------------------------------------------------------------------

struct Spec008Frame {
    int frame_id = 0;
    int anchor_a = 0;
    int anchor_b = 0;
    int n = 0;
    int k_free = 0;
    std::vector<int> moving_vertices;
    BigRat R_f;
    int64_t weight_scale = 0;
    std::vector<std::pair<RatBox, RatBox>> Q_f;  // length n
    // Precomputed g(Q_f[moving_vertices[t]]) for sx in {0,1}, sy in {0,1}, t in 0..k_free-1
    std::array<std::array<std::vector<std::pair<RatBox, RatBox>>, 2>, 2> tilde_Q_mov;
    // Exact integer inner/outer fast bounds equivalent to max(h/U - tq.lo, tq.hi - l/U) <= R_f:
    // l >= ceil((tq.hi - R_f) * U) and h <= floor((tq.lo + R_f) * U)
    std::array<std::array<std::vector<PtBox>, 2>, 2> allowed_box_mov;
};

struct Spec008VerifiedHeader {
    int n = 0;
    int k_free = 0;
    int64_t U = 0;
    int64_t U2 = 0;
    int nx = 0;
    int ny = 0;
    int64_t ymax_num = 0;
    int64_t ymax_den = 0;
    int64_t L_n = 0;
    int root_pre_sweeps = 0;
    RatBox z_box;
    RatBox u_box;
    std::vector<std::pair<int, int>> unit_edges;
    std::vector<std::pair<int, int>> diam_edges;
    std::vector<int> active_degrees;
    int min_active_degree = 0;
    int k3_unit_triangles = 0;
    std::vector<Spec008Frame> frames;
};

inline std::vector<Spec008Frame> parse_and_verify_spec008_frames(
    const JsonArena& ja,
    uint32_t frames_arr_id,
    int n,
    int64_t U,
    const std::vector<std::pair<int, int>>& unit_edges,
    const std::vector<std::pair<int, int>>& diam_edges,
    const std::vector<std::vector<std::pair<RatBox, RatBox>>>& Q_frames
) {
    const int k_free = n - 2;
    const uint32_t n_frames = ja.arr_size(frames_arr_id);
    verify_check(n_frames == diam_edges.size() && Q_frames.size() == diam_edges.size(),
                 "local_frames count != diam_edges count");

    std::vector<Spec008Frame> out;
    out.reserve(n_frames);
    const RatBox one_rb(BigRat(1));
    const BigRat u_rat(U);

    for (uint32_t fi = 0; fi < n_frames; ++fi) {
        uint32_t f_obj = ja.arr_elem(frames_arr_id, fi);
        int64_t fid64 = ja.as_int64(ja.req_key(f_obj, "frame_id"));
        verify_check(fid64 == static_cast<int64_t>(fi), "local_frames frame_id mismatch");

        uint32_t anc_id = ja.req_key(f_obj, "anchor");
        verify_check(ja.arr_size(anc_id) == 2, "frame anchor len != 2");
        int a = checked_narrow_int(ja.as_int64(ja.arr_elem(anc_id, 0)), 0, n, "frame anchor a");
        int b = checked_narrow_int(ja.as_int64(ja.arr_elem(anc_id, 1)), 0, n, "frame anchor b");
        verify_check(std::make_pair(a, b) == diam_edges[fi], "frame anchor != diam_edges[f]");

        std::vector<int> expected_mov;
        for (int i = 0; i < n; ++i) {
            if (i != a && i != b) expected_mov.push_back(i);
        }
        uint32_t mov_id = ja.req_key(f_obj, "moving_vertices");
        verify_check(static_cast<int>(ja.arr_size(mov_id)) == k_free, "frame moving_vertices len != k");
        std::vector<int> mov(static_cast<size_t>(k_free));
        for (int t = 0; t < k_free; ++t) {
            mov[t] = checked_narrow_int(ja.as_int64(ja.arr_elem(mov_id, static_cast<uint32_t>(t))),
                                        0, n, "frame moving_vertex out of range");
        }
        verify_check(mov == expected_mov, "frame moving_vertices mismatch");

        BigRat R_f = req_strict_rat(ja, ja.req_key(f_obj, "R_f"));
        verify_check(R_f > BigRat(0) && R_f < BigRat(1), "frame R_f must lie in (0, 1)");
        int64_t w_scale = ja.as_int64(ja.req_key(f_obj, "weight_scale"));
        verify_check(w_scale > 0, "frame weight_scale must be > 0");

        const auto& Qf = Q_frames[fi];
        struct SignedQfEdge {
            int i;
            int j;
            int sgn;
            int qf;
            RatBox two_sgn_dx;  // 2 * sgn * (Qf[i].x - Qf[j].x)
            RatBox two_sgn_dy;  // 2 * sgn * (Qf[i].y - Qf[j].y)
        };
        std::vector<SignedQfEdge> edges;
        edges.reserve(unit_edges.size() + diam_edges.size() - 1);
        for (auto [ei, ej] : unit_edges) {
            bool ia = (ei == a || ei == b);
            bool ja_anc = (ej == a || ej == b);
            verify_check(!(ia && ja_anc), "unit edge cannot coincide with diameter anchor");
            int qf = (ia || ja_anc) ? 2 : 8;
            edges.push_back(SignedQfEdge{
                ei, ej, -1, qf,
                RatBox(BigRat(-2)) * (Qf[ei].first - Qf[ej].first),
                RatBox(BigRat(-2)) * (Qf[ei].second - Qf[ej].second)
            });
        }
        for (auto [ei, ej] : diam_edges) {
            if (ei == a && ej == b) continue;
            edges.push_back(SignedQfEdge{
                ei, ej, +1, 0,
                RatBox(BigRat(2)) * (Qf[ei].first - Qf[ej].first),
                RatBox(BigRat(2)) * (Qf[ei].second - Qf[ej].second)
            });
        }

        const int dim = 2 * k_free;
        uint32_t w_arr = ja.req_key(f_obj, "weights");
        verify_check(static_cast<int>(ja.arr_size(w_arr)) == 2 * dim, "frame weights row count != 4k");

        const BigRat inv_ws(1, w_scale);
        const RatBox inv_ws_box(inv_ws);

        for (int dir = 0; dir < 2 * dim; ++dir) {
            uint32_t row_id = ja.arr_elem(w_arr, static_cast<uint32_t>(dir));
            verify_check(ja.arr_size(row_id) == edges.size(), "frame weight vector len != active non-anchor edges");
            std::vector<int64_t> w_row(edges.size());
            i128 qf_w_sum128 = 0;
            for (size_t e = 0; e < edges.size(); ++e) {
                int64_t wv = ja.as_int64(ja.arr_elem(row_id, static_cast<uint32_t>(e)));
                verify_check(wv >= 0, "negative Lemma 3.1 weight forbidden");
                w_row[e] = wv;
                qf_w_sum128 = add128(qf_w_sum128, mul128(static_cast<i128>(edges[e].qf), static_cast<i128>(wv)));
            }

            // Compute r_v = v - sum_e (w_{v,e} / weight_scale) * A_e(Q_f*) in exact RatBox arithmetic!
            BigRat E_v(0);
            for (int col = 0; col < dim; ++col) {
                int pt = mov[col / 2];
                int ax = col % 2;
                RatBox sum_wA(BigRat(0));
                for (size_t e = 0; e < edges.size(); ++e) {
                    int64_t wv = w_row[e];
                    if (wv == 0) continue;
                    const auto& ed = edges[e];
                    if (pt == ed.i) {
                        const RatBox& a_iv = (ax == 0) ? ed.two_sgn_dx : ed.two_sgn_dy;
                        sum_wA = sum_wA + RatBox(BigRat(wv)) * a_iv;
                    } else if (pt == ed.j) {
                        const RatBox& a_iv = (ax == 0) ? ed.two_sgn_dx : ed.two_sgn_dy;
                        sum_wA = sum_wA - RatBox(BigRat(wv)) * a_iv;
                    }
                }
                int target = (col == dir / 2) ? ((dir % 2 == 0) ? 1 : -1) : 0;
                RatBox r_vm = RatBox(BigRat(target)) - (sum_wA * inv_ws_box);
                E_v = E_v + max_abs_ratbox(r_vm);
            }

            // Convert qf_w_sum128 to BigInt safely
            verify_check(qf_w_sum128 >= 0 && qf_w_sum128 <= static_cast<i128>(INT64_MAX),
                         "qf_w_sum exceeds int64_t");
            BigRat quad_term = R_f * BigRat(static_cast<int64_t>(qf_w_sum128)) * inv_ws;
            verify_check(E_v + quad_term < BigRat(1),
                         "Lock 4 interval-tolerant Lemma 3.1 check E_v + R_f * sum(qf_e * w_e) < 1 failed");
        }

        Spec008Frame sf;
        sf.frame_id = static_cast<int>(fi);
        sf.anchor_a = a;
        sf.anchor_b = b;
        sf.n = n;
        sf.k_free = k_free;
        sf.moving_vertices = std::move(mov);
        sf.R_f = std::move(R_f);
        sf.weight_scale = w_scale;
        sf.Q_f = Qf;

        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                sf.tilde_Q_mov[sx][sy].resize(static_cast<size_t>(k_free));
                sf.allowed_box_mov[sx][sy].resize(static_cast<size_t>(k_free));
                for (int t = 0; t < k_free; ++t) {
                    int v = sf.moving_vertices[t];
                    RatBox tqx = sx ? (one_rb - Qf[v].first) : Qf[v].first;
                    RatBox tqy = sy ? (-Qf[v].second) : Qf[v].second;
                    int64_t l_min_x = ceil_bigrat_i64((tqx.hi - sf.R_f) * u_rat);
                    int64_t h_max_x = floor_bigrat_i64((tqx.lo + sf.R_f) * u_rat);
                    int64_t l_min_y = ceil_bigrat_i64((tqy.hi - sf.R_f) * u_rat);
                    int64_t h_max_y = floor_bigrat_i64((tqy.lo + sf.R_f) * u_rat);
                    verify_check(l_min_x <= h_max_x && l_min_y <= h_max_y,
                                 "Empty allowed integer box for Lemma 3.1 frame");
                    sf.tilde_Q_mov[sx][sy][t] = {std::move(tqx), std::move(tqy)};
                    sf.allowed_box_mov[sx][sy][t] = PtBox{Seg{l_min_x, h_max_x}, Seg{l_min_y, h_max_y}};
                }
            }
        }
        out.push_back(std::move(sf));
    }
    return out;
}

// Lock 4 exact local leaf verifier: verifies pi bijection on {0..k-1} (strict int64_t check
// BEFORE narrowing!) and exact BigRat outward containment against tilde_Q_f* = g(pi(Q_f*))!
inline int verify_local_spec008_exact(
    const BoxState& st,
    const std::vector<Spec008Frame>& frames,
    int64_t f_idx64,
    int64_t sx64,
    int64_t sy64,
    const int64_t* raw_pi,
    size_t pi_len,
    int64_t U
) {
    verify_check(2 <= st.n && st.n <= MAX_N, "BoxState.n out of range");
    verify_check(st.pts[0].x.lo == 0 && st.pts[0].x.hi == 0 &&
                 st.pts[0].y.lo == 0 && st.pts[0].y.hi == 0 &&
                 st.pts[1].x.lo == U && st.pts[1].x.hi == U &&
                 st.pts[1].y.lo == 0 && st.pts[1].y.hi == 0,
                 "local leaf fixed diameter anchors violated");
    verify_check(frames.size() <= 1024, "frames table too large");
    int f_idx = checked_narrow_int(f_idx64, 0, static_cast<int64_t>(frames.size()), "local f_idx out of range");
    int sx = checked_narrow_int(sx64, 0, 2, "local sx out of range");
    int sy = checked_narrow_int(sy64, 0, 2, "local sy out of range");

    const Spec008Frame& sf = frames[static_cast<size_t>(f_idx)];
    const int k = st.n - 2;
    verify_check(sf.k_free == k && pi_len == static_cast<size_t>(k), "local perm pi length != k_free");

    uint32_t seen_mask = 0U;
    std::array<int, MAX_N> pi{};
    for (int s = 0; s < k; ++s) {
        int v_mov = checked_narrow_int(raw_pi[s], 0, k, "local perm pi entry out of range");
        verify_check((seen_mask & (1U << v_mov)) == 0U, "local perm pi is not a bijection");
        seen_mask |= (1U << v_mov);
        pi[s] = v_mov;
    }
    verify_check(seen_mask == ((1U << k) - 1U), "local perm pi failed full bijection mask");

    const auto& tq_vec = sf.tilde_Q_mov[sx][sy];
    const BigUInt u_den(static_cast<uint64_t>(U));
    for (int s = 0; s < k; ++s) {
        const PtBox& pb = st.pts[2 + s];
        const auto& [tqx, tqy] = tq_vec[static_cast<size_t>(pi[s])];
        BigRat lx(BigInt(pb.x.lo), u_den);
        BigRat hx(BigInt(pb.x.hi), u_den);
        BigRat ly(BigInt(pb.y.lo), u_den);
        BigRat hy(BigInt(pb.y.hi), u_den);

        verify_check(hx - tqx.lo <= sf.R_f && tqx.hi - lx <= sf.R_f,
                     "local leaf x-interval exceeds certified outward Q_f* radius R_f");
        verify_check(hy - tqy.lo <= sf.R_f && tqy.hi - ly <= sf.R_f,
                     "local leaf y-interval exceeds certified outward Q_f* radius R_f");
    }
    return f_idx;
}

// Fast exact B&B generator matcher for Spec 008 local leaves
struct Spec008LocalMatch {
    int f_idx = 0;
    int sx = 0;
    int sy = 0;
    int k_free = 0;
    std::array<int64_t, MAX_N> pi{};  // slot s in 0..k-1 -> moving vertex idx in 0..k-1
};

inline bool try_match_local_spec008(
    const BoxState& st,
    const std::vector<Spec008Frame>& frames,
    int64_t U,
    Spec008LocalMatch& out_match
) {
    const int k = st.n - 2;
    for (size_t fi = 0; fi < frames.size(); ++fi) {
        const Spec008Frame& sf = frames[fi];
        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                const auto& allow = sf.allowed_box_mov[sx][sy];
                std::array<uint32_t, MAX_N> slot_cands{};
                bool possible = true;
                for (int s = 0; s < k; ++s) {
                    const PtBox& pb = st.pts[2 + s];
                    uint32_t mask = 0U;
                    for (int t = 0; t < k; ++t) {
                        const PtBox& ab = allow[t];
                        if (pb.x.lo >= ab.x.lo && pb.x.hi <= ab.x.hi &&
                            pb.y.lo >= ab.y.lo && pb.y.hi <= ab.y.hi) {
                            mask |= (1U << t);
                        }
                    }
                    if (mask == 0U) {
                        possible = false;
                        break;
                    }
                    slot_cands[s] = mask;
                }
                if (!possible) continue;

                std::array<int, MAX_N> chosen_t{};
                auto bt = [&](auto& self, int s, uint32_t used) -> bool {
                    if (s == k) return true;
                    uint32_t av = slot_cands[s] & ~used;
                    while (av) {
                        int t = __builtin_ctz(av);
                        av &= (av - 1U);
                        chosen_t[s] = t;
                        if (self(self, s + 1, used | (1U << t))) return true;
                    }
                    return false;
                };

                if (bt(bt, 0, 0U)) {
                    out_match.f_idx = static_cast<int>(fi);
                    out_match.sx = sx;
                    out_match.sy = sy;
                    out_match.k_free = k;
                    for (int s = 0; s < k; ++s) out_match.pi[s] = chosen_t[s];
                    // Verify directly with exact BigRat Lock 4 verifier before accepting!
                    verify_local_spec008_exact(st, frames, out_match.f_idx, sx, sy,
                                               out_match.pi.data(), static_cast<size_t>(k), U);
                    return true;
                }
            }
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// 5. Complete Lock 1 + Lock 3 + Lock 4 Header Verifier (n = 12, n = 10, n = 13)
// ---------------------------------------------------------------------------

inline Spec008VerifiedHeader verify_spec008_header_and_frames(
    const JsonArena& ja,
    uint32_t root_obj,
    uint32_t gt_meta_obj,
    bool require_gt_fields
) {
    strict_validate_json_arena_clean(ja);
    verify_check(ja.as_str(ja.req_key(root_obj, "schema")) == "erdos103_spec008_exact_certificate_v1",
                 "Certificate schema != erdos103_spec008_exact_certificate_v1");

    int n = checked_narrow_int(ja.as_int64(ja.req_key(root_obj, "n")), 10, 14, "Unsupported size n");
    verify_check(n == 12 || n == 10 || n == 13, "Spec 008 targets n in {12, 10, 13}");
    int k_free = checked_narrow_int(ja.as_int64(ja.req_key(root_obj, "k_free")), 8, 12, "Invalid k_free");
    verify_check(k_free == n - 2, "k_free != n - 2");

    Spec008VerifiedHeader out;
    out.n = n;
    out.k_free = k_free;

    // Locked Spec 008 Grid & Lock 1 Parameters
    const int exp_nx = 4;
    const int exp_ny = (n == 13) ? 9 : 8;
    const int64_t exp_U = (n == 13) ? (9LL * (1LL << 25)) : (1LL << 25);
    const int64_t exp_L = (n == 12) ? 133020603725856LL
                        : (n == 10) ? 145965703161741LL
                                    : 9184044689683951LL;
    const int exp_pre_sweeps = (n == 13) ? 2 : 0;

    out.nx = exp_nx;
    out.ny = exp_ny;
    out.ymax_num = 7;
    out.ymax_den = 8;
    out.U = exp_U;
    out.U2 = static_cast<int64_t>(mul128(exp_U, exp_U));
    out.root_pre_sweeps = exp_pre_sweeps;

    if (require_gt_fields) {
        verify_check(ja.as_int64(ja.req_key(gt_meta_obj, "n")) == n &&
                     ja.as_int64(ja.req_key(gt_meta_obj, "grid_U")) == exp_U &&
                     ja.as_int64(ja.req_key(gt_meta_obj, "nx")) == exp_nx &&
                     ja.as_int64(ja.req_key(gt_meta_obj, "ny")) == exp_ny &&
                     ja.as_int64(ja.req_key(gt_meta_obj, "ymax_num")) == 7 &&
                     ja.as_int64(ja.req_key(gt_meta_obj, "ymax_den")) == 8 &&
                     ja.as_str(ja.req_key(gt_meta_obj, "v4_canonical_mode")) == "full_orbit_min_lex" &&
                     ja.as_int64(ja.req_key(gt_meta_obj, "root_pre_sweeps")) == exp_pre_sweeps,
                     "global_tree grid/V_4 header mismatch against Spec 008 contract");
    }

    uint32_t core = ja.req_key(root_obj, "core_algebra");
    out.L_n = ja.as_int64(ja.req_key(core, "L_n"));
    verify_check(out.L_n > 0, "L_n must be positive");
    if (require_gt_fields) {
        verify_check(ja.as_int64(ja.req_key(gt_meta_obj, "lower_squared_grid")) == out.L_n,
                     "global_tree lower_squared_grid != core_algebra L_n");
    }

    // Lock 1 Grid Soundness & Cell Exclusivity Checks in Exact Checked __int128
    verify_check(out.U % (4 * out.ny) == 0 && (7LL * out.U) % (4 * out.ny) == 0 && (7LL * out.U) % 8 == 0,
                 "Grid step dx/dy/ymax not exact integers");
    const int64_t dx = out.U / out.nx;
    const int64_t dy = (7LL * out.U) / (4LL * out.ny);
    const int64_t ymax_U = (7LL * out.U) / 8LL;
    verify_check(mul128(4, mul128(ymax_U, ymax_U)) > mul128(3, out.U2),
                 "Lock 1 failed: 4 * ymax_U^2 <= 3 * U^2");
    verify_check(add128(mul128(dx, dx), mul128(dy, dy)) < static_cast<i128>(out.L_n),
                 "Lock 1 cell exclusivity failed: dx^2 + dy^2 >= L_n");

    // Parse active edges & verify active degrees >= 3 (z_0 = 0) and #K_3
    auto parse_edges = [&](std::string_view key) {
        uint32_t arr = ja.req_key(core, key);
        std::vector<std::pair<int, int>> res;
        std::pair<int, int> prev{-1, -1};
        for (uint32_t i = 0; i < ja.arr_size(arr); ++i) {
            uint32_t e = ja.arr_elem(arr, i);
            verify_check(ja.arr_size(e) == 2, "edge pair len != 2");
            int u = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 0)), 0, n, "edge u out of range");
            int v = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 1)), 0, n, "edge v out of range");
            verify_check(u < v, "edge pair not u < v");
            std::pair<int, int> cur{u, v};
            verify_check(cur > prev, "edge list not strictly sorted");
            prev = cur;
            res.push_back(cur);
        }
        return res;
    };
    out.unit_edges = parse_edges("unit_edges");
    out.diam_edges = parse_edges("diam_edges");

    if (n == 12) verify_check(out.unit_edges.size() == 21 && out.diam_edges.size() == 6, "n=12 edge counts");
    if (n == 10) verify_check(out.unit_edges.size() == 13 && out.diam_edges.size() == 5, "n=10 edge counts");
    if (n == 13) verify_check(out.unit_edges.size() == 19 && out.diam_edges.size() == 6, "n=13 edge counts");

    std::set<std::pair<int, int>> unit_set(out.unit_edges.begin(), out.unit_edges.end());
    std::set<std::pair<int, int>> diam_set(out.diam_edges.begin(), out.diam_edges.end());
    std::set<std::tuple<int, int, int>> all_active_set;
    std::vector<ActiveEdge> all_active_vec;
    out.active_degrees.assign(static_cast<size_t>(n), 0);

    for (auto [u, v] : out.unit_edges) {
        verify_check(!diam_set.count({u, v}), "unit_edges and diam_edges overlap");
        all_active_set.insert({u, v, 1});
        all_active_vec.push_back(ActiveEdge{u, v, 1});
        ++out.active_degrees[u];
        ++out.active_degrees[v];
    }
    for (auto [u, v] : out.diam_edges) {
        all_active_set.insert({u, v, 2});
        all_active_vec.push_back(ActiveEdge{u, v, 2});
        ++out.active_degrees[u];
        ++out.active_degrees[v];
    }

    uint32_t ad_arr = ja.req_key(core, "active_degrees");
    verify_check(static_cast<int>(ja.arr_size(ad_arr)) == n, "active_degrees len != n");
    for (int i = 0; i < n; ++i) {
        verify_check(ja.as_int64(ja.arr_elem(ad_arr, static_cast<uint32_t>(i))) == out.active_degrees[i],
                     "active_degrees entry mismatch");
    }
    out.min_active_degree = *std::min_element(out.active_degrees.begin(), out.active_degrees.end());
    verify_check(ja.as_int64(ja.req_key(core, "min_active_degree")) == out.min_active_degree &&
                 out.min_active_degree >= 3,
                 "Active-Degree-0 Monotonicity check failed: min_active_degree < 3");

    int k3_cnt = 0;
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            if (!unit_set.count({a, b})) continue;
            for (int c = b + 1; c < n; ++c) {
                if (unit_set.count({a, c}) && unit_set.count({b, c})) ++k3_cnt;
            }
        }
    }
    out.k3_unit_triangles = k3_cnt;
    verify_check(ja.as_int64(ja.req_key(core, "k3_unit_triangles")) == k3_cnt, "k3_unit_triangles mismatch");

    // Minimal polynomial, Rabin irreducibility, Sturm isolation, and Lock 1 L_n cutoff inequality
    uint32_t mp_obj = ja.req_key(core, "minimal_polynomial");
    uint32_t poly_arr = ja.req_key(mp_obj, "coefficients_lo_to_hi");
    const int exp_deg = (n == 12) ? 2 : (n == 10) ? 22 : 18;
    verify_check(static_cast<int>(ja.arr_size(poly_arr)) == exp_deg + 1, "minimal_polynomial degree mismatch");
    std::vector<int64_t> p_int(static_cast<size_t>(exp_deg + 1));
    RatPoly p_rat;
    for (int i = 0; i <= exp_deg; ++i) {
        p_int[i] = ja.as_int64(ja.arr_elem(poly_arr, static_cast<uint32_t>(i)));
        p_rat.emplace_back(p_int[i]);
    }
    int64_t rabin_p = ja.as_int64(ja.req_key(mp_obj, "rabin_prime"));
    verify_rabin_irreducible_mod_p(p_int, rabin_p);

    uint32_t zb_arr = ja.req_key(mp_obj, "z_bracket");
    verify_check(ja.arr_size(zb_arr) == 2, "z_bracket len != 2");
    BigRat z_lo = req_strict_rat(ja, ja.arr_elem(zb_arr, 0));
    BigRat z_hi = req_strict_rat(ja, ja.arr_elem(zb_arr, 1));
    BigRat max_z_width(BigInt(1), BigUInt::pow10(28));
    verify_check(z_lo > BigRat(1) && z_lo < z_hi && (z_hi - z_lo) <= max_z_width,
                 "z_bracket width exceeds 10^-28");

    verify_check((poly_eval_rat(p_rat, z_lo) * poly_eval_rat(p_rat, z_hi)).sign() < 0,
                 "P_n lacks strict sign change across z_bracket");
    verify_check(sturm_variations(p_int, z_lo) - sturm_variations(p_int, z_hi) == 1,
                 "Sturm root count != 1 on z_bracket");

    // Lock 1 exact rational-integer cutoff cross-multiplication check:
    // L_n * z_hi_num <= U_n^2 * z_hi_den AND (L_n + 1) * z_lo_num > U_n^2 * z_lo_den
    verify_check(z_lo.num.sign > 0 && z_hi.num.sign > 0, "z_bracket endpoints must be positive");
    BigUInt u2_big(static_cast<uint64_t>(out.U2));
    BigUInt lhs_hi = BigUInt::mul(BigUInt(static_cast<uint64_t>(out.L_n)), z_hi.num.mag);
    BigUInt rhs_hi = BigUInt::mul(u2_big, z_hi.den);
    BigUInt lhs_lo = BigUInt::mul(BigUInt(static_cast<uint64_t>(out.L_n + 1)), z_lo.num.mag);
    BigUInt rhs_lo = BigUInt::mul(u2_big, z_lo.den);
    verify_check(lhs_hi <= rhs_hi && lhs_lo > rhs_lo,
                 "Lock 1 exact cutoff L_n = floor(U_n^2 / z_n*) check failed");
    verify_check(out.L_n == exp_L, "L_n does not match Spec 008 locked cutoff");

    out.z_box = RatBox(z_lo, z_hi);
    out.u_box = RatBox(BigRat(1)) / out.z_box;

    auto parse_sqrt3_bracket = [&]() -> RatBox {
        uint32_t sb = ja.req_key(core, "sqrt3_bracket");
        verify_check(ja.arr_size(sb) == 2, "sqrt3_bracket len != 2");
        BigRat s_lo = req_strict_rat(ja, ja.arr_elem(sb, 0));
        BigRat s_hi = req_strict_rat(ja, ja.arr_elem(sb, 1));
        BigRat max_sw(BigInt(1), BigUInt::pow10(60));
        verify_check(s_lo > BigRat(0) && s_lo < s_hi && (s_hi - s_lo) <= max_sw,
                     "sqrt3_bracket width exceeds 10^-60");
        verify_check(s_lo * s_lo < BigRat(3) && BigRat(3) < s_hi * s_hi,
                     "sqrt3_bracket failed s_lo^2 < 3 < s_hi^2");
        return RatBox(std::move(s_lo), std::move(s_hi));
    };

    std::string_view mode = ja.as_str(ja.req_key(core, "mode"));
    std::vector<std::vector<std::pair<RatBox, RatBox>>> Q_frames;
    Q_frames.reserve(out.diam_edges.size());

    if (n == 12) {
        verify_check(mode == "q_sqrt3_exact", "n=12 requires mode == q_sqrt3_exact");
        const std::vector<int64_t> exp_p12 = {13, -10, 1};
        verify_check(p_int == exp_p12, "P_12 != z^2 - 10z + 13");
        int64_t disc12 = p_int[1] * p_int[1] - 4 * p_int[2] * p_int[0];
        int64_t sq_d = pure_int_isqrt64(disc12);
        verify_check(disc12 == 48 && sq_d * sq_d != disc12, "P_12 discriminant square check failed");

        RatBox s3_box = parse_sqrt3_bracket();

        auto parse_q3 = [&](uint32_t pair_id) -> Q3 {
            verify_check(ja.arr_size(pair_id) == 2, "Q(sqrt(3)) pair len != 2");
            return Q3(req_strict_rat(ja, ja.arr_elem(pair_id, 0)),
                      req_strict_rat(ja, ja.arr_elem(pair_id, 1)));
        };
        Q3 z_q3 = parse_q3(ja.req_key(core, "z_q_sqrt3"));
        Q3 u_q3 = parse_q3(ja.req_key(core, "u_q_sqrt3"));
        verify_check(z_q3 == Q3(BigRat(5), BigRat(2)), "z_q_sqrt3 != 5 + 2*sqrt(3)");
        verify_check(z_q3 * z_q3 - Q3(BigRat(10)) * z_q3 + Q3(BigRat(13)) == Q3(BigRat(0)),
                     "P_12(5 + 2*sqrt(3)) != 0 in Q(sqrt(3))");
        verify_check(z_q3 * u_q3 == Q3(BigRat(1)), "z_q_sqrt3 * u_q_sqrt3 != 1");

        RatBox z_from_s3 = z_q3.to_ratbox(s3_box);
        verify_check(z_from_s3.lo == z_lo && z_from_s3.hi == z_hi,
                     "n=12 z_bracket must equal exact 5 + 2*sqrt3_bracket");
        RatBox u_from_s3 = u_q3.to_ratbox(s3_box);

        auto parse_q3_pts = [&](std::string_view key) {
            uint32_t arr = ja.req_key(core, key);
            verify_check(static_cast<int>(ja.arr_size(arr)) == 12, "Q(sqrt(3)) point count != 12");
            std::vector<std::pair<Q3, Q3>> pts(12);
            for (int i = 0; i < 12; ++i) {
                uint32_t pt = ja.arr_elem(arr, static_cast<uint32_t>(i));
                verify_check(ja.arr_size(pt) == 2, "point dim != 2");
                pts[i] = {parse_q3(ja.arr_elem(pt, 0)), parse_q3(ja.arr_elem(pt, 1))};
            }
            return pts;
        };

        auto unnorm = parse_q3_pts("unnorm_coords_q_sqrt3");
        auto q0 = parse_q3_pts("frame0_coords_q_sqrt3");

        // Verify all 66 pairs on unnormalized S_12* in exact Q(sqrt(3))
        for (int i = 0; i < 12; ++i) {
            for (int j = i + 1; j < 12; ++j) {
                Q3 dx_q = unnorm[i].first - unnorm[j].first;
                Q3 dy_q = unnorm[i].second - unnorm[j].second;
                Q3 d2 = dx_q * dx_q + dy_q * dy_q;
                if (unit_set.count({i, j})) {
                    verify_check(d2 == Q3(BigRat(1)), "n=12 unnormalized unit edge != 1");
                } else if (diam_set.count({i, j})) {
                    verify_check(d2 == z_q3, "n=12 unnormalized diam edge != 5 + 2*sqrt(3)");
                } else {
                    RatBox d2_iv = d2.to_ratbox(s3_box);
                    verify_check(d2_iv.lo > BigRat(1) && d2_iv.hi < z_lo,
                                 "n=12 unnormalized inactive pair not strictly in (1, 5+2*sqrt(3))");
                }
            }
        }

        // Verify q0 is exact similarity normalization of unnorm onto diam_edges[0]
        auto [a0, b0] = out.diam_edges[0];
        Q3 vx0 = unnorm[b0].first - unnorm[a0].first;
        Q3 vy0 = unnorm[b0].second - unnorm[a0].second;
        for (int k = 0; k < 12; ++k) {
            Q3 dx_q = unnorm[k].first - unnorm[a0].first;
            Q3 dy_q = unnorm[k].second - unnorm[a0].second;
            Q3 exp_qx = (dx_q * vx0 + dy_q * vy0) / z_q3;
            Q3 exp_qy = (dy_q * vx0 - dx_q * vy0) / z_q3;
            verify_check(q0[k].first == exp_qx && q0[k].second == exp_qy,
                         "n=12 frame0_coords_q_sqrt3 mismatch vs complex normalization");
        }
        verify_check(q0[a0] == std::make_pair(Q3(BigRat(0)), Q3(BigRat(0))) &&
                     q0[b0] == std::make_pair(Q3(BigRat(1)), Q3(BigRat(0))),
                     "n=12 frame 0 anchors != (0,0), (1,0)");

        // Verify all 66 pairs on normalized frame 0
        for (int i = 0; i < 12; ++i) {
            for (int j = i + 1; j < 12; ++j) {
                Q3 dx_q = q0[i].first - q0[j].first;
                Q3 dy_q = q0[i].second - q0[j].second;
                Q3 d2 = dx_q * dx_q + dy_q * dy_q;
                if (unit_set.count({i, j})) {
                    verify_check(d2 == u_q3, "n=12 frame 0 unit edge != (5-2*sqrt(3))/13");
                } else if (diam_set.count({i, j})) {
                    verify_check(d2 == Q3(BigRat(1)), "n=12 frame 0 diam edge != 1");
                } else {
                    RatBox d2_iv = d2.to_ratbox(s3_box);
                    verify_check(d2_iv.lo > u_from_s3.hi && d2_iv.hi < BigRat(1),
                                 "n=12 frame 0 inactive pair not strictly in (u, 1)");
                }
            }
        }

        // Rigidly derive ALL 6 frames f = 0..5 from frame 0 in exact Q(sqrt(3)) via
        // (z_k - z_{a_f}) * conj(z_{b_f} - z_{a_f}) (zero square roots beyond sqrt(3)!)
        for (size_t fi = 0; fi < out.diam_edges.size(); ++fi) {
            auto [af, bf] = out.diam_edges[fi];
            Q3 dvx = q0[bf].first - q0[af].first;
            Q3 dvy = q0[bf].second - q0[af].second;
            verify_check(dvx * dvx + dvy * dvy == Q3(BigRat(1)),
                         "n=12 frame vector norm^2 != 1 in Q(sqrt(3))");
            std::vector<std::pair<RatBox, RatBox>> Qf(12);
            for (int k = 0; k < 12; ++k) {
                Q3 dx_q = q0[k].first - q0[af].first;
                Q3 dy_q = q0[k].second - q0[af].second;
                Q3 qfx = dx_q * dvx + dy_q * dvy;
                Q3 qfy = dy_q * dvx - dx_q * dvy;
                if (k == af) verify_check(qfx == Q3(BigRat(0)) && qfy == Q3(BigRat(0)), "qf[af] != (0,0)");
                if (k == bf) verify_check(qfx == Q3(BigRat(1)) && qfy == Q3(BigRat(0)), "qf[bf] != (1,0)");
                Qf[k] = {qfx.to_ratbox(s3_box), qfy.to_ratbox(s3_box)};
            }
            Q_frames.push_back(std::move(Qf));
        }
    } else if (n == 10) {
        verify_check(mode == "krawczyk_frame0_17x17", "n=10 requires mode == krawczyk_frame0_17x17");
        BigRat max_r10(BigInt(1), BigUInt::pow10(35));
        Frame0KrawczykResult f0 = verify_frame0_cartesian_krawczyk(
            ja, ja.req_key(core, "frame0_krawczyk"),
            10, out.diam_edges[0], all_active_set, max_r10
        );
        verify_check(BigRat(1) / f0.u_box.hi == z_lo && BigRat(1) / f0.u_box.lo == z_hi,
                     "n=10 z_bracket must equal [1/u_hi, 1/u_lo] from Frame 0 Krawczyk");
        out.u_box = f0.u_box;

        verify_kronecker_rur_witness(
            ja, ja.req_key(core, "kronecker_rur_witness"),
            10, p_int, out.z_box, all_active_vec, out.diam_edges[0], f0.Q0_pts, f0.u_box
        );

        for (size_t fi = 0; fi < out.diam_edges.size(); ++fi) {
            auto [af, bf] = out.diam_edges[fi];
            Q_frames.push_back(propagate_frame_quadratic_from_frame0(f0.Q0_pts, static_cast<int>(fi), af, bf));
        }
    } else if (n == 13) {
        verify_check(mode == "krawczyk_eisenstein_7x7_and_frame0_23x23",
                     "n=13 requires mode == krawczyk_eisenstein_7x7_and_frame0_23x23");
        RatBox s3_box = parse_sqrt3_bracket();

        // (a) Verify exact 7x7 Eisenstein Krawczyk contraction + 25-active-edge polynomial span
        uint32_t ek_obj = ja.req_key(core, "eisenstein_7x7_krawczyk");
        constexpr int D_EIS = 7;
        uint32_t forms_arr = ja.req_key(ek_obj, "forms");
        verify_check(static_cast<int>(ja.arr_size(forms_arr)) == 2 * n, "Eisenstein forms rows != 26");
        std::vector<std::vector<BigRat>> forms(static_cast<size_t>(2 * n), std::vector<BigRat>(D_EIS));
        for (int r = 0; r < 2 * n; ++r) {
            uint32_t row_id = ja.arr_elem(forms_arr, static_cast<uint32_t>(r));
            verify_check(static_cast<int>(ja.arr_size(row_id)) == D_EIS, "Eisenstein forms cols != 7");
            for (int c = 0; c < D_EIS; ++c) {
                forms[r][c] = req_strict_rat(ja, ja.arr_elem(row_id, static_cast<uint32_t>(c)));
            }
        }

        uint32_t eq7_arr = ja.req_key(ek_obj, "equations");
        verify_check(static_cast<int>(ja.arr_size(eq7_arr)) == D_EIS, "Eisenstein equations len != 7");
        std::vector<ActiveEdge> eqs7;
        for (int r = 0; r < D_EIS; ++r) {
            uint32_t e = ja.arr_elem(eq7_arr, static_cast<uint32_t>(r));
            verify_check(ja.arr_size(e) == 3, "Eisenstein eq len != 3");
            int ei = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 0)), 0, n, "eq7 i");
            int ej = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 1)), 0, n, "eq7 j");
            int ek = checked_narrow_int(ja.as_int64(ja.arr_elem(e, 2)), 1, 3, "eq7 kind");
            verify_check(all_active_set.count({ei, ej, ek}) > 0, "eq7 not in active edges");
            eqs7.push_back(ActiveEdge{ei, ej, ek});
        }

        uint32_t c7_arr = ja.req_key(ek_obj, "center");
        verify_check(static_cast<int>(ja.arr_size(c7_arr)) == D_EIS, "c7 len != 7");
        std::vector<BigRat> c7(D_EIS);
        for (int k = 0; k < D_EIS; ++k) c7[k] = req_strict_rat(ja, ja.arr_elem(c7_arr, static_cast<uint32_t>(k)));
        BigRat r7 = req_strict_rat(ja, ja.req_key(ek_obj, "radius"));
        BigRat max_r7(BigInt(1), BigUInt::pow10(35));
        verify_check(r7 > BigRat(0) && r7 <= max_r7, "n=13 7x7 Eisenstein radius must be <= 10^-35");

        int64_t Y7_scale = ja.as_int64(ja.req_key(ek_obj, "Y_scale"));
        uint32_t y7_arr = ja.req_key(ek_obj, "Y_int");
        verify_check(static_cast<int>(ja.arr_size(y7_arr)) == D_EIS, "Y7 rows != 7");
        std::vector<std::vector<int64_t>> Y7(D_EIS, std::vector<int64_t>(D_EIS));
        for (int r = 0; r < D_EIS; ++r) {
            uint32_t row_id = ja.arr_elem(y7_arr, static_cast<uint32_t>(r));
            verify_check(static_cast<int>(ja.arr_size(row_id)) == D_EIS, "Y7 cols != 7");
            for (int c = 0; c < D_EIS; ++c) Y7[r][c] = ja.as_int64(ja.arr_elem(row_id, static_cast<uint32_t>(c)));
        }

        std::vector<RatBox> X_box;
        X_box.reserve(D_EIS);
        for (int k = 0; k < D_EIS; ++k) X_box.emplace_back(c7[k] - r7, c7[k] + r7);

        verify_check(X_box[6].lo == z_lo && X_box[6].hi == z_hi,
                     "n=13 z_bracket must equal 7x7 Eisenstein z interval");

        // Evaluate Eisenstein coordinates at center c7 and over X_box
        std::vector<std::pair<BigRat, BigRat>> eis_c(static_cast<size_t>(n));
        std::vector<std::pair<RatBox, RatBox>> eis_iv(static_cast<size_t>(n));
        for (int i = 0; i < n; ++i) {
            BigRat uc = forms[2 * i][0];
            BigRat vc = forms[2 * i + 1][0];
            RatBox u_iv(uc);
            RatBox v_iv(vc);
            for (int k = 1; k < D_EIS; ++k) {
                const BigRat& fu = forms[2 * i][k];
                const BigRat& fv = forms[2 * i + 1][k];
                if (!fu.is_zero()) {
                    uc = uc + fu * c7[k - 1];
                    u_iv = u_iv + RatBox(fu) * X_box[k - 1];
                }
                if (!fv.is_zero()) {
                    vc = vc + fv * c7[k - 1];
                    v_iv = v_iv + RatBox(fv) * X_box[k - 1];
                }
            }
            eis_c[i] = {std::move(uc), std::move(vc)};
            eis_iv[i] = {std::move(u_iv), std::move(v_iv)};
        }

        std::vector<BigRat> F7_c(D_EIS);
        std::vector<std::vector<RatBox>> J7_Q(D_EIS, std::vector<RatBox>(D_EIS, RatBox(BigRat(0))));
        for (int r = 0; r < D_EIS; ++r) {
            const auto& eq = eqs7[r];
            BigRat du_c = eis_c[eq.i].first - eis_c[eq.j].first;
            BigRat dv_c = eis_c[eq.i].second - eis_c[eq.j].second;
            BigRat tgt_c = (eq.kind == 1) ? BigRat(1) : c7[6];
            F7_c[r] = (du_c * du_c + du_c * dv_c + dv_c * dv_c) - tgt_c;

            RatBox du_iv = eis_iv[eq.i].first - eis_iv[eq.j].first;
            RatBox dv_iv = eis_iv[eq.i].second - eis_iv[eq.j].second;
            RatBox g_u = RatBox(BigRat(2)) * du_iv + dv_iv;
            RatBox g_v = du_iv + RatBox(BigRat(2)) * dv_iv;
            for (int k = 1; k < D_EIS; ++k) {
                BigRat ddu = forms[2 * eq.i][k] - forms[2 * eq.j][k];
                BigRat ddv = forms[2 * eq.i + 1][k] - forms[2 * eq.j + 1][k];
                J7_Q[r][k - 1] = g_u * RatBox(ddu) + g_v * RatBox(ddv);
            }
            J7_Q[r][6] = (eq.kind == 1) ? RatBox(BigRat(0)) : RatBox(BigRat(-1));
        }
        verify_krawczyk_linear_step(D_EIS, r7, Y7_scale, Y7, F7_c, J7_Q);

        // Verify ALL 25 active edges reduce identically to the 7 Eisenstein equations!
        verify_all_edges_in_eisenstein_span(forms, eqs7, all_active_vec, D_EIS);

        // Convert X_box to outward Cartesian boxes and verify all 53 inactive pairs lie in (1, z_lo)
        const RatBox half_rb(BigRat(1, 2));
        std::vector<std::pair<RatBox, RatBox>> cart13(static_cast<size_t>(n));
        for (int i = 0; i < n; ++i) {
            cart13[i] = {
                eis_iv[i].first + eis_iv[i].second * half_rb,
                eis_iv[i].second * s3_box * half_rb
            };
        }
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (unit_set.count({i, j}) || diam_set.count({i, j})) continue;
                RatBox dx_c = cart13[i].first - cart13[j].first;
                RatBox dy_c = cart13[i].second - cart13[j].second;
                RatBox d2 = dx_c.square() + dy_c.square();
                verify_check(d2.lo > BigRat(1) && d2.hi < z_lo,
                             "n=13 inactive pair not strictly in (1, z) across 7x7 box X*");
            }
        }

        // (b) Map X* rigidly into Frame 0 -> Q_0^sym (radius <= 10^-32)
        auto [a0, b0] = out.diam_edges[0];
        RatBox vx0 = cart13[b0].first - cart13[a0].first;
        RatBox vy0 = cart13[b0].second - cart13[a0].second;
        std::vector<std::pair<RatBox, RatBox>> Q0_sym(static_cast<size_t>(n));
        Q0_sym[a0] = {RatBox(BigRat(0)), RatBox(BigRat(0))};
        Q0_sym[b0] = {RatBox(BigRat(1)), RatBox(BigRat(0))};
        BigRat max_rad_sym(BigInt(1), BigUInt::pow10(32));
        BigRat two_rat(2);
        for (int k = 0; k < n; ++k) {
            if (k == a0 || k == b0) continue;
            RatBox dx_c = cart13[k].first - cart13[a0].first;
            RatBox dy_c = cart13[k].second - cart13[a0].second;
            RatBox qx = (dx_c * vx0 + dy_c * vy0) / out.z_box;
            RatBox qy = (dy_c * vx0 - dx_c * vy0) / out.z_box;
            verify_check((qx.hi - qx.lo) <= two_rat * max_rad_sym &&
                         (qy.hi - qy.lo) <= two_rat * max_rad_sym,
                         "n=13 Q_0^sym coordinate radius exceeds 10^-32");
            Q0_sym[k] = {std::move(qx), std::move(qy)};
        }
        RatBox U_sym = RatBox(BigRat(1)) / out.z_box;
        out.u_box = U_sym;

        // Also verify direct 23x23 Frame-0 Krawczyk contraction on Q_0* supset Q_0^sym (radius <= 10^-28)
        BigRat max_r23(BigInt(1), BigUInt::pow10(28));
        Frame0KrawczykResult f0_23 = verify_frame0_cartesian_krawczyk(
            ja, ja.req_key(core, "frame0_krawczyk"),
            13, out.diam_edges[0], all_active_set, max_r23
        );
        for (int k = 0; k < n; ++k) {
            verify_check(Q0_sym[k].first.inside(f0_23.Q0_pts[k].first.lo, f0_23.Q0_pts[k].first.hi) &&
                         Q0_sym[k].second.inside(f0_23.Q0_pts[k].second.lo, f0_23.Q0_pts[k].second.hi),
                         "n=13 Q_0^sym not contained inside 23x23 Krawczyk box Q_0*");
        }
        verify_check(U_sym.inside(f0_23.u_box.lo, f0_23.u_box.hi),
                     "n=13 U^sym not contained inside 23x23 Krawczyk u_box");

        // Verify Kronecker RUR algebraic proof in Q[z]/(P_13(z)) with Q0_alg subset Q0_sym subset Q0*
        verify_kronecker_rur_witness(
            ja, ja.req_key(core, "kronecker_rur_witness"),
            13, p_int, out.z_box, all_active_vec, out.diam_edges[0], Q0_sym, U_sym
        );

        // (c) Propagate frames f = 1..5 from Q_0^sym via square-root-free quadratic rigid motion
        for (size_t fi = 0; fi < out.diam_edges.size(); ++fi) {
            auto [af, bf] = out.diam_edges[fi];
            Q_frames.push_back(propagate_frame_quadratic_from_frame0(Q0_sym, static_cast<int>(fi), af, bf));
        }
    }

    // Lock 4: Parse & verify interval-tolerant Lemma 3.1 weights over Q_frames
    out.frames = parse_and_verify_spec008_frames(
        ja, ja.req_key(root_obj, "local_frames"),
        n, out.U, out.unit_edges, out.diam_edges, Q_frames
    );

    return out;
}

// ---------------------------------------------------------------------------
// 6. Lock 2 Compact Canonical Root Enumeration (< 1 MiB RAM for n=12, 10, 13!)
// ---------------------------------------------------------------------------

inline bool run_2sweep_n13_on_mask(
    uint32_t mask,
    const std::vector<erdos103::g1::CellBox>& pool_boxes,
    int64_t U,
    erdos103::g1::UInt128 L_u128,
    erdos103::g1::UInt128 U2_u128,
    BoxState* opt_out_post2
) {
    using namespace erdos103::g1;
    uint8_t tv[11];
    unpack_mask_11(mask, tv);

    int64_t boxes[13][2][2];
    boxes[0][0][0] = 0; boxes[0][0][1] = 0; boxes[0][1][0] = 0; boxes[0][1][1] = 0;
    boxes[1][0][0] = U; boxes[1][0][1] = U; boxes[1][1][0] = 0; boxes[1][1][1] = 0;
    for (int s = 0; s < 11; ++s) {
        const CellBox& cb = pool_boxes[tv[s]];
        boxes[2 + s][0][0] = cb.x_lo;
        boxes[2 + s][0][1] = cb.x_hi;
        boxes[2 + s][1][0] = cb.y_lo;
        boxes[2 + s][1][1] = cb.y_hi;
    }

    for (int sweep = 0; sweep < 2; ++sweep) {
        bool changed = false;
        for (int i = 1; i < 13; ++i) {
            for (int j = 0; j < i; ++j) {
                const int64_t nx = iv_gap(boxes[i][0][0], boxes[i][0][1], boxes[j][0][0], boxes[j][0][1]);
                const int64_t ny = iv_gap(boxes[i][1][0], boxes[i][1][1], boxes[j][1][0], boxes[j][1][1]);
                const UInt128 dmin2 = erdos103::g1::add128(
                    mul64(static_cast<uint64_t>(nx), static_cast<uint64_t>(nx)),
                    mul64(static_cast<uint64_t>(ny), static_cast<uint64_t>(ny))
                );
                if (cmp128(dmin2, U2_u128) > 0) return false;

                const int64_t fx = iv_reach(boxes[i][0][0], boxes[i][0][1], boxes[j][0][0], boxes[j][0][1]);
                const int64_t fy = iv_reach(boxes[i][1][0], boxes[i][1][1], boxes[j][1][0], boxes[j][1][1]);
                if (fx < 0 || fy < 0) return false;
                const UInt128 dmax2 = erdos103::g1::add128(
                    mul64(static_cast<uint64_t>(fx), static_cast<uint64_t>(fx)),
                    mul64(static_cast<uint64_t>(fy), static_cast<uint64_t>(fy))
                );
                if (cmp128(dmax2, L_u128) < 0) return false;

                const int tgts[4] = {i, i, j, j};
                const int oths[4] = {j, j, i, i};
                const int axes[4] = {0, 1, 0, 1};
                for (int ord = 0; ord < 4; ++ord) {
                    const int tgt = tgts[ord], oth = oths[ord], ax = axes[ord], oax = 1 - ax;
                    const int64_t min_o = iv_gap(boxes[tgt][oax][0], boxes[tgt][oax][1],
                                                 boxes[oth][oax][0], boxes[oth][oax][1]);
                    const UInt128 min_o2 = mul64(static_cast<uint64_t>(min_o), static_cast<uint64_t>(min_o));
                    if (cmp128(min_o2, U2_u128) > 0) return false;
                    const UInt128 rem_hi = erdos103::g1::sub128(U2_u128, min_o2);
                    const UInt128 up_u128 = ceilsqrt128(rem_hi);
                    const int64_t up = static_cast<int64_t>(up_u128.lo);
                    const int64_t a0 = boxes[tgt][ax][0], b0 = boxes[tgt][ax][1];
                    const int64_t c0 = boxes[oth][ax][0], d0 = boxes[oth][ax][1];
                    const int64_t u1 = (a0 >= c0 - up) ? a0 : (c0 - up);
                    const int64_t v1 = (b0 <= d0 + up) ? b0 : (d0 + up);
                    if (u1 != a0 || v1 != b0) {
                        if (u1 > v1) return false;
                        boxes[tgt][ax][0] = u1;
                        boxes[tgt][ax][1] = v1;
                        changed = true;
                    }
                    const int64_t max_o = iv_reach(boxes[tgt][oax][0], boxes[tgt][oax][1],
                                                   boxes[oth][oax][0], boxes[oth][oax][1]);
                    if (max_o < 0) return false;
                    const UInt128 max_o2 = mul64(static_cast<uint64_t>(max_o), static_cast<uint64_t>(max_o));
                    if (cmp128(max_o2, L_u128) < 0) {
                        const UInt128 z = erdos103::g1::sub128(L_u128, max_o2);
                        const int64_t lo_k = static_cast<int64_t>(isqrt128(z));
                        const int64_t a2 = boxes[tgt][ax][0], b2 = boxes[tgt][ax][1];
                        int64_t u2 = a2, v2 = b2;
                        if (b2 - c0 < lo_k && d0 - lo_k < v2) v2 = d0 - lo_k;
                        if (d0 - a2 < lo_k && c0 + lo_k > u2) u2 = c0 + lo_k;
                        if (u2 != a2 || v2 != b2) {
                            if (u2 > v2) return false;
                            boxes[tgt][ax][0] = u2;
                            boxes[tgt][ax][1] = v2;
                            changed = true;
                        }
                    }
                }
            }
        }
        if (!changed) break;
    }

    if (opt_out_post2 != nullptr) {
        opt_out_post2->n = 13;
        for (int p = 0; p < 13; ++p) {
            opt_out_post2->pts[p] = PtBox{
                Seg{boxes[p][0][0], boxes[p][0][1]},
                Seg{boxes[p][1][0], boxes[p][1][1]}
            };
        }
    }
    return true;
}

inline uint32_t apply_perm_mask32(uint32_t mask, const int perm[32]) {
    uint32_t out = 0U;
    while (mask != 0U) {
        uint32_t lsb = mask & (~mask + 1U);
        int v = __builtin_ctz(lsb);
        mask ^= lsb;
        out |= (1U << perm[v]);
    }
    return out;
}

inline bool lex_le_mask32(uint32_t a, uint32_t b) {
    if (a == b) return true;
    uint32_t diff = a ^ b;
    uint32_t lsb = diff & (~diff + 1U);
    return (a & lsb) != 0U;
}

struct CompactSpec008Roots {
    int n = 0;
    int k_free = 0;
    int nx = 0;
    int ny = 0;
    int64_t U = 0;
    int64_t U2 = 0;
    int64_t lo = 0;
    int root_pre_sweeps = 0;
    uint64_t total_cliques = 0;
    uint64_t v4_canonical_cliques = 0;
    std::vector<erdos103::g1::CellBox> pool_boxes;
    std::vector<int> pool_cids;
    std::array<int, 32> rx_pos{};
    std::array<int, 32> ry_pos{};
    std::array<int, 32> rxy_pos{};
    std::vector<uint32_t> root_masks;  // 4 bytes per root (< 530 KiB even for n=13!)

    size_t size() const { return root_masks.size(); }

    BoxState materialize(size_t r_idx) const {
        uint32_t mask = root_masks[r_idx];
        if (root_pre_sweeps == 2) {
            BoxState post2{};
            bool ok = run_2sweep_n13_on_mask(
                mask, pool_boxes, U,
                erdos103::g1::u128_from_u64(static_cast<uint64_t>(lo)),
                erdos103::g1::u128_from_u64(static_cast<uint64_t>(U2)),
                &post2
            );
            verify_check(ok, "Internal error: surviving n=13 root mask failed 2-sweep materialization");
            return post2;
        }
        BoxState st;
        st.n = n;
        st.pts[0] = PtBox{Seg{0, 0}, Seg{0, 0}};
        st.pts[1] = PtBox{Seg{U, U}, Seg{0, 0}};
        uint32_t rem = mask;
        for (int s = 0; s < k_free; ++s) {
            uint32_t lsb = rem & (~rem + 1U);
            int pos = __builtin_ctz(lsb);
            rem ^= lsb;
            const auto& cb = pool_boxes[static_cast<size_t>(pos)];
            st.pts[2 + s] = PtBox{Seg{cb.x_lo, cb.x_hi}, Seg{cb.y_lo, cb.y_hi}};
        }
        return st;
    }
};

inline CompactSpec008Roots enumerate_spec008_roots_compact(
    const Spec008VerifiedHeader& hdr,
    int n_threads
) {
    using namespace erdos103::g1;
    CompactSpec008Roots out;
    out.n = hdr.n;
    out.k_free = hdr.k_free;
    out.nx = hdr.nx;
    out.ny = hdr.ny;
    out.U = hdr.U;
    out.U2 = hdr.U2;
    out.lo = hdr.L_n;
    out.root_pre_sweeps = hdr.root_pre_sweeps;

    const int64_t dx = hdr.U / hdr.nx;
    const int64_t dy = (7LL * hdr.U) / (4LL * hdr.ny);
    const int64_t ymax = (7LL * hdr.U) / 8LL;
    const UInt128 L_u128 = u128_from_u64(static_cast<uint64_t>(hdr.L_n));
    const UInt128 U2_u128 = u128_from_u64(static_cast<uint64_t>(hdr.U2));

    const CellBox end0{0, 0, 0, 0};
    const CellBox end1{hdr.U, hdr.U, 0, 0};
    std::vector<int> cid_to_pos(static_cast<size_t>(hdr.nx * hdr.ny), -1);

    for (int ix = 0; ix < hdr.nx; ++ix) {
        for (int iy = 0; iy < hdr.ny; ++iy) {
            int cid = hdr.ny * ix + iy;
            CellBox cb{ix * dx, (ix + 1) * dx, -ymax + iy * dy, -ymax + (iy + 1) * dy};
            if (cell_pair_possible(cb, end0, L_u128, U2_u128) &&
                cell_pair_possible(cb, end1, L_u128, U2_u128)) {
                cid_to_pos[static_cast<size_t>(cid)] = static_cast<int>(out.pool_boxes.size());
                out.pool_boxes.push_back(cb);
                out.pool_cids.push_back(cid);
            }
        }
    }
    const int m = static_cast<int>(out.pool_boxes.size());
    verify_check(m >= hdr.k_free && m <= 31, "Valid cell pool size out of bitmask32 range");

    uint32_t compat[32]{};
    for (int a = 0; a < m; ++a) {
        for (int b = a + 1; b < m; ++b) {
            if (cell_pair_possible(out.pool_boxes[a], out.pool_boxes[b], L_u128, U2_u128)) {
                compat[a] |= (1U << b);
                compat[b] |= (1U << a);
            }
        }
    }

    for (int a = 0; a < m; ++a) {
        int cid = out.pool_cids[a];
        int ix = cid / hdr.ny;
        int iy = cid % hdr.ny;
        out.rx_pos[a] = cid_to_pos[static_cast<size_t>(hdr.ny * ((hdr.nx - 1) - ix) + iy)];
        out.ry_pos[a] = cid_to_pos[static_cast<size_t>(hdr.ny * ix + ((hdr.ny - 1) - iy))];
        out.rxy_pos[a] = cid_to_pos[static_cast<size_t>(hdr.ny * ((hdr.nx - 1) - ix) + ((hdr.ny - 1) - iy))];
        verify_check(out.rx_pos[a] >= 0 && out.ry_pos[a] >= 0 && out.rxy_pos[a] >= 0,
                     "V_4 symmetry mapped outside valid cell pool");
    }

    // Build deterministic lex-ordered depth-2 seeds
    struct SeedPair { uint32_t chosen; uint32_t avail; };
    std::vector<SeedPair> seeds;
    const uint32_t full_mask = static_cast<uint32_t>((1ULL << m) - 1ULL);
    const int k = hdr.k_free;
    for (int v0 = 0; v0 <= m - k; ++v0) {
        uint32_t rem0 = full_mask & static_cast<uint32_t>(~((1ULL << (v0 + 1)) - 1ULL));
        uint32_t av1 = rem0 & compat[v0];
        while (__builtin_popcount(av1) >= k - 1) {
            uint32_t lsb1 = av1 & (~av1 + 1U);
            int v1 = __builtin_ctz(lsb1);
            av1 ^= lsb1;
            uint32_t av2 = av1 & compat[v1];
            if (__builtin_popcount(av2) >= k - 2) {
                seeds.push_back(SeedPair{(1U << v0) | (1U << v1), av2});
            }
        }
    }

    std::vector<std::vector<uint32_t>> seed_masks(seeds.size());
    uint64_t tot_cliques = 0;
    uint64_t tot_v4 = 0;
    uint64_t orb1 = 0, orb2 = 0, orb4 = 0;

    const int eff_threads = std::max(1, n_threads);
    #pragma omp parallel for num_threads(eff_threads) schedule(dynamic, 1) \
        reduction(+:tot_cliques, tot_v4, orb1, orb2, orb4)
    for (size_t s_idx = 0; s_idx < seeds.size(); ++s_idx) {
        auto& vec = seed_masks[s_idx];
        auto rec = [&](auto& self, int depth, uint32_t chosen_mask, uint32_t avail) -> void {
            int need = k - depth;
            if (need == 0) {
                ++tot_cliques;
                uint32_t mx = apply_perm_mask32(chosen_mask, out.rx_pos.data());
                if (!lex_le_mask32(chosen_mask, mx)) return;
                uint32_t my = apply_perm_mask32(chosen_mask, out.ry_pos.data());
                if (!lex_le_mask32(chosen_mask, my)) return;
                uint32_t mxy = apply_perm_mask32(chosen_mask, out.rxy_pos.data());
                if (!lex_le_mask32(chosen_mask, mxy)) return;

                ++tot_v4;
                int stab = 1 + (mx == chosen_mask ? 1 : 0) +
                               (my == chosen_mask ? 1 : 0) +
                               (mxy == chosen_mask ? 1 : 0);
                int orb = 4 / stab;
                if (orb == 1) ++orb1;
                else if (orb == 2) ++orb2;
                else ++orb4;

                if (hdr.root_pre_sweeps == 2) {
                    if (!run_2sweep_n13_on_mask(chosen_mask, out.pool_boxes, hdr.U, L_u128, U2_u128, nullptr)) {
                        return;
                    }
                }
                vec.push_back(chosen_mask);
                return;
            }
            uint32_t tmp = avail;
            while (__builtin_popcount(tmp) >= need) {
                uint32_t lsb = tmp & (~tmp + 1U);
                int v = __builtin_ctz(lsb);
                tmp ^= lsb;
                uint32_t nxt = tmp & compat[v];
                if (__builtin_popcount(nxt) >= need - 1) {
                    self(self, depth + 1, chosen_mask | lsb, nxt);
                }
            }
        };
        rec(rec, 2, seeds[s_idx].chosen, seeds[s_idx].avail);
    }

    verify_check(orb1 * 1ULL + orb2 * 2ULL + orb4 * 4ULL == tot_cliques,
                 "Lock 2 Burnside V_4 orbit partition identity failed");

    size_t total_surv = 0;
    for (const auto& sv : seed_masks) total_surv += sv.size();
    out.root_masks.reserve(total_surv);
    for (auto& sv : seed_masks) {
        out.root_masks.insert(out.root_masks.end(), sv.begin(), sv.end());
        std::vector<uint32_t>().swap(sv);
    }
    out.total_cliques = tot_cliques;
    out.v4_canonical_cliques = tot_v4;

    if (hdr.n == 12) {
        verify_check(tot_cliques == 299728ULL && tot_v4 == 75114ULL && out.root_masks.size() == 75114ULL,
                     "Lock 2 n=12 V_4 canonical root count != 75,114");
    } else if (hdr.n == 10) {
        verify_check(tot_cliques == 246246ULL && tot_v4 == 61726ULL && out.root_masks.size() == 61726ULL,
                     "Lock 2 n=10 V_4 canonical root count != 61,726");
    } else if (hdr.n == 13) {
        verify_check(tot_cliques == 4534920ULL && tot_v4 == 1133982ULL && out.root_masks.size() == 132528ULL,
                     "Lock 2 n=13 4x9 canonical/post-2-sweep root count mismatch");
    }
    return out;
}

// ---------------------------------------------------------------------------
// 7. Bounded-RSS (< 50 MiB) Streaming Layer-1 Verifier (`cert_engine verify`)
// ---------------------------------------------------------------------------

enum class PreorderActKind : uint8_t {
    VerifyNode = 0,
    AfterLeftChild = 1,
    CloseSplitBracket = 2,
};

struct PreorderAction {
    PreorderActKind kind = PreorderActKind::VerifyNode;
    int depth = 0;
    BoxState box{};
};

template <typename Cursor>
inline void verify_spec008_preorder_subtree(
    Cursor& cur,
    size_t r_idx,
    const BoxState& start_box,
    int start_depth,
    const std::vector<Spec008Frame>& frames,
    int64_t expected_lo,
    int64_t U,
    int64_t U2,
    std::vector<PreorderAction>& todo,
    std::vector<FarkasPair>& fp_buf,
    std::string& tag_buf,
    TreeCounts& loc_counts,
    std::array<uint64_t, 16>& loc_by_f,
    int& inout_r_max_d,
    uint64_t& inout_r_leaves
) {
    todo.clear();
    todo.push_back(PreorderAction{PreorderActKind::VerifyNode, start_depth, start_box});

    while (!todo.empty()) {
        PreorderAction act = todo.back();
        todo.pop_back();

        if (act.kind == PreorderActKind::CloseSplitBracket) {
            cur.expect_char(']');
            continue;
        }
        if (act.kind == PreorderActKind::AfterLeftChild) {
            cur.expect_char(',');
            todo.push_back(PreorderAction{PreorderActKind::CloseSplitBracket, 0, BoxState{}});
            todo.push_back(PreorderAction{PreorderActKind::VerifyNode, act.depth, act.box});
            continue;
        }

        if (act.depth > inout_r_max_d) inout_r_max_d = act.depth;

        BoxState pts;
        bool non_empty = propagate_exact_pure_int(act.box, expected_lo, U2, pts);

        cur.skip_ws();
        int pk = cur.peek();
        if (pk != '[') {
            int64_t z = cur.read_strict_int64();
            verify_check(z == 0, "Expected 0 or array for certificate node");
            verify_check(!non_empty, "unexcluded interval leaf at root " + std::to_string(r_idx));
            ++loc_counts.interval;
            ++inout_r_leaves;
            continue;
        }

        verify_check(non_empty, "non-zero certificate node on empty interval box");
        cur.get();  // consume '['
        cur.skip_ws();
        verify_check(cur.peek() != ']', "malformed empty certificate node array");

        if (cur.peek() == '"') {
            cur.read_string_token(nullptr, &tag_buf);
            if (tag_buf == "C") {
                cur.expect_char(',');
                int64_t a = cur.read_strict_int64();
                cur.expect_char(',');
                int64_t hx = cur.read_strict_int64();
                cur.expect_char(',');
                int64_t hy = cur.read_strict_int64();
                cur.expect_char(']');
                verify_cone_exact(pts, a, hx, hy, U, U2);
                ++loc_counts.cone;
                ++inout_r_leaves;
            } else if (tag_buf == "F") {
                cur.expect_char(',');
                cur.expect_char('[');
                cur.skip_ws();
                verify_check(cur.peek() != ']', "empty Farkas weight list");
                fp_buf.clear();
                while (true) {
                    cur.expect_char('[');
                    int64_t code = cur.read_strict_int64();
                    cur.expect_char(',');
                    int64_t w = cur.read_strict_int64();
                    cur.expect_char(']');
                    fp_buf.push_back(FarkasPair{code, w});
                    cur.skip_ws();
                    int fsep = cur.get();
                    if (fsep == ',') continue;
                    if (fsep == ']') break;
                    throw VerifyError("Expected ',' or ']' in Farkas weight list");
                }
                cur.expect_char(']');
                verify_farkas_exact(pts, fp_buf.data(), fp_buf.size(), expected_lo, U2);
                ++loc_counts.dual;
                ++inout_r_leaves;
            } else if (tag_buf == "L") {
                cur.expect_char(',');
                cur.expect_char('[');
                int64_t f_idx = cur.read_strict_int64();
                cur.expect_char(',');
                int64_t sx = cur.read_strict_int64();
                cur.expect_char(',');
                int64_t sy = cur.read_strict_int64();
                cur.expect_char(']');
                cur.expect_char(',');
                cur.expect_char('[');
                std::array<int64_t, MAX_N> raw_pi{};
                size_t pi_len = 0;
                cur.skip_ws();
                if (cur.peek() == ']') {
                    cur.get();
                } else {
                    while (true) {
                        verify_check(pi_len < MAX_N, "local perm pi exceeds MAX_N");
                        // Keep full 64-bit value before checked narrowing in verify_local_spec008_exact!
                        raw_pi[pi_len++] = cur.read_strict_int64();
                        cur.skip_ws();
                        int lsep = cur.get();
                        if (lsep == ',') continue;
                        if (lsep == ']') break;
                        throw VerifyError("Expected ',' or ']' in local perm pi");
                    }
                }
                cur.expect_char(']');
                int f_used = verify_local_spec008_exact(pts, frames, f_idx, sx, sy,
                                                        raw_pi.data(), pi_len, U);
                ++loc_counts.local;
                if (0 <= f_used && f_used < 16) ++loc_by_f[static_cast<size_t>(f_used)];
                ++inout_r_leaves;
            } else {
                throw VerifyError("Unknown leaf tag: " + tag_buf);
            }
        } else {
            int64_t idx64 = cur.read_strict_int64();
            cur.expect_char(',');
            int64_t axis64 = cur.read_strict_int64();
            cur.expect_char(',');
            int64_t cut = cur.read_strict_int64();
            cur.expect_char(',');
            int idx = checked_narrow_int(idx64, 2, pts.n, "invalid split point index");
            int axis = checked_narrow_int(axis64, 0, 2, "invalid split axis");
            int64_t lo_c = pts.pts[static_cast<size_t>(idx)][axis].lo;
            int64_t hi_c = pts.pts[static_cast<size_t>(idx)][axis].hi;
            verify_check(lo_c < cut && cut < hi_c, "split cut outside contracted box interval");
            BoxState left_bs = pts;
            BoxState right_bs = pts;
            left_bs.pts[static_cast<size_t>(idx)][axis].hi = cut;
            right_bs.pts[static_cast<size_t>(idx)][axis].lo = cut;
            ++loc_counts.split;
            todo.push_back(PreorderAction{PreorderActKind::AfterLeftChild, act.depth + 1, right_bs});
            todo.push_back(PreorderAction{PreorderActKind::VerifyNode, act.depth + 1, left_bs});
        }
    }
    if (inout_r_max_d > loc_counts.max_depth) loc_counts.max_depth = inout_r_max_d;
}

inline size_t validate_and_mark_root_key(
    std::string_view ksv,
    size_t n_roots,
    std::vector<uint8_t>& seen_key
) {
    verify_check(!ksv.empty(), "empty key in nontrivial");
    for (char ch : ksv) {
        verify_check(ch >= '0' && ch <= '9', "non-digit key in nontrivial");
    }
    verify_check(ksv.size() == 1 || ksv[0] != '0', "leading-zero non-canonical key in nontrivial");
    int64_t r_idx = 0;
    auto [ptr, ec] = std::from_chars(ksv.data(), ksv.data() + ksv.size(), r_idx);
    verify_check(ec == std::errc() && ptr == ksv.data() + ksv.size(), "unparseable key in nontrivial");
    verify_check(0 <= r_idx && static_cast<size_t>(r_idx) < n_roots, "extraneous root index in nontrivial");
    size_t ur = static_cast<size_t>(r_idx);
    verify_check(!seen_key[ur], "duplicate root key in nontrivial");
    seen_key[ur] = 1;
    return ur;
}

struct VerifyReplaySummary {
    TreeCounts counts{};
    std::array<uint64_t, 16> local_by_frame{};
    uint32_t nontrivial_len = 0;
};

inline VerifyReplaySummary stream_verify_spec008_nontrivial(
    JsonByteStream& s,
    const CompactSpec008Roots& compact_roots,
    const std::vector<Spec008Frame>& frames,
    int64_t expected_lo,
    int64_t U,
    int64_t U2,
    int n_threads
) {
    const size_t n_roots = compact_roots.size();
    std::vector<uint8_t> seen_key(n_roots, 0);
    VerifyReplaySummary out{};

    s.skip_ws();
    verify_check(s.get() == '{', "nontrivial must be JSON object");
    s.skip_ws();
    const bool empty_nt = (s.peek() == '}');
    if (empty_nt) {
        s.get();
    }

    if (!empty_nt) {
        if (n_threads <= 1) {
            std::string key_str;
            std::string tag_buf;
            std::vector<PreorderAction> todo;
            todo.reserve(160);
            std::vector<FarkasPair> fp_buf;
            fp_buf.reserve(64);

            while (true) {
                s.read_string_token(nullptr, &key_str);
                size_t r_idx = validate_and_mark_root_key(key_str, n_roots, seen_key);
                ++out.nontrivial_len;
                s.expect_char(':');

                int r_max_d = 0;
                uint64_t r_leaves = 0;
                verify_spec008_preorder_subtree(
                    s, r_idx, compact_roots.materialize(r_idx), 0,
                    frames, expected_lo, U, U2,
                    todo, fp_buf, tag_buf, out.counts, out.local_by_frame,
                    r_max_d, r_leaves
                );

                s.skip_ws();
                int sep = s.get();
                if (sep == ',') continue;
                if (sep == '}') break;
                throw VerifyError("Expected ',' or '}' in streamed nontrivial object");
            }
        } else {
            constexpr int PARALLEL_SPLIT_DEPTH = 10;
            constexpr size_t MAX_BATCH_ITEMS = 192;
            constexpr size_t MAX_BATCH_BYTES = 512 * 1024;

            struct QueuedSubtree {
                size_t r_idx = 0;
                int start_depth = 0;
                BoxState start_box{};
                std::string raw_json;
            };
            std::vector<QueuedSubtree> batch;
            batch.reserve(MAX_BATCH_ITEMS);
            size_t batch_bytes = 0;

            auto flush_batch = [&]() {
                if (batch.empty()) return;
                std::string first_err;
                std::atomic<bool> had_err{false};
                const size_t bsz = batch.size();

                #pragma omp parallel num_threads(n_threads)
                {
                    TreeCounts loc_counts{};
                    std::array<uint64_t, 16> loc_by_f{};
                    std::vector<PreorderAction> todo;
                    todo.reserve(160);
                    std::vector<FarkasPair> fp_buf;
                    fp_buf.reserve(64);
                    std::string tag_buf;

                    #pragma omp for schedule(dynamic, 1)
                    for (size_t bi = 0; bi < bsz; ++bi) {
                        if (had_err.load(std::memory_order_acquire)) continue;
                        try {
                            QueuedSubtree& q = batch[bi];
                            MemJsonCursor mcur(q.raw_json);
                            int sub_max_d = q.start_depth;
                            uint64_t sub_leaves = 0;
                            verify_spec008_preorder_subtree(
                                mcur, q.r_idx, q.start_box, q.start_depth,
                                frames, expected_lo, U, U2,
                                todo, fp_buf, tag_buf, loc_counts, loc_by_f,
                                sub_max_d, sub_leaves
                            );
                            verify_check(mcur.eof(), "Trailing tokens in parallel subtree slice");
                            std::string().swap(q.raw_json);
                        } catch (const std::exception& ex) {
                            #pragma omp critical
                            {
                                if (!had_err.load(std::memory_order_relaxed)) {
                                    first_err = ex.what();
                                    had_err.store(true, std::memory_order_release);
                                }
                            }
                        }
                    }

                    #pragma omp critical
                    {
                        out.counts.add(loc_counts);
                        for (size_t f = 0; f < 16; ++f) out.local_by_frame[f] += loc_by_f[f];
                    }
                }
                batch.clear();
                batch_bytes = 0;
                if (had_err.load(std::memory_order_acquire)) {
                    throw VerifyError(first_err);
                }
            };

            std::string key_str;
            std::string leaf_tag_buf;
            std::vector<PreorderAction> top_todo;
            top_todo.reserve(64);
            std::vector<PreorderAction> leaf_todo;
            leaf_todo.reserve(8);
            std::vector<FarkasPair> fp_buf;
            fp_buf.reserve(64);

            while (true) {
                s.read_string_token(nullptr, &key_str);
                size_t r_idx = validate_and_mark_root_key(key_str, n_roots, seen_key);
                ++out.nontrivial_len;
                s.expect_char(':');

                top_todo.clear();
                top_todo.push_back(PreorderAction{PreorderActKind::VerifyNode, 0, compact_roots.materialize(r_idx)});

                while (!top_todo.empty()) {
                    PreorderAction act = top_todo.back();
                    top_todo.pop_back();

                    if (act.kind == PreorderActKind::CloseSplitBracket) {
                        s.expect_char(']');
                        continue;
                    }
                    if (act.kind == PreorderActKind::AfterLeftChild) {
                        s.expect_char(',');
                        top_todo.push_back(PreorderAction{PreorderActKind::CloseSplitBracket, 0, BoxState{}});
                        top_todo.push_back(PreorderAction{PreorderActKind::VerifyNode, act.depth, act.box});
                        continue;
                    }

                    if (act.depth >= PARALLEL_SPLIT_DEPTH) {
                        QueuedSubtree qs;
                        qs.r_idx = r_idx;
                        qs.start_depth = act.depth;
                        qs.start_box = act.box;
                        s.scan_value(&qs.raw_json);
                        batch_bytes += qs.raw_json.size();
                        batch.push_back(std::move(qs));
                        if (batch.size() >= MAX_BATCH_ITEMS || batch_bytes >= MAX_BATCH_BYTES) {
                            flush_batch();
                        }
                        continue;
                    }

                    s.skip_ws();
                    if (s.peek() != '[') {
                        int d_loc = act.depth;
                        uint64_t lv_loc = 0;
                        verify_spec008_preorder_subtree(
                            s, r_idx, act.box, act.depth,
                            frames, expected_lo, U, U2,
                            leaf_todo, fp_buf, leaf_tag_buf, out.counts, out.local_by_frame,
                            d_loc, lv_loc
                        );
                        continue;
                    }

                    if (act.depth > out.counts.max_depth) out.counts.max_depth = act.depth;
                    BoxState pts;
                    bool non_empty = propagate_exact_pure_int(act.box, expected_lo, U2, pts);
                    verify_check(non_empty, "non-zero certificate node on empty interval box");
                    s.get();  // consume '['
                    s.skip_ws();
                    verify_check(s.peek() != ']', "malformed empty certificate node array");

                    if (s.peek() == '"') {
                        QueuedSubtree qs;
                        qs.r_idx = r_idx;
                        qs.start_depth = act.depth;
                        qs.start_box = act.box;
                        qs.raw_json.push_back('[');
                        s.read_string_token(&qs.raw_json, nullptr);
                        s.skip_ws();
                        while (s.peek() == ',') {
                            qs.raw_json.push_back(static_cast<char>(s.get()));
                            s.scan_value(&qs.raw_json);
                            s.skip_ws();
                        }
                        s.expect_char(']');
                        qs.raw_json.push_back(']');
                        batch_bytes += qs.raw_json.size();
                        batch.push_back(std::move(qs));
                        if (batch.size() >= MAX_BATCH_ITEMS || batch_bytes >= MAX_BATCH_BYTES) {
                            flush_batch();
                        }
                    } else {
                        int64_t idx64 = s.read_strict_int64();
                        s.expect_char(',');
                        int64_t axis64 = s.read_strict_int64();
                        s.expect_char(',');
                        int64_t cut = s.read_strict_int64();
                        s.expect_char(',');
                        int idx = checked_narrow_int(idx64, 2, pts.n, "invalid split point index");
                        int axis = checked_narrow_int(axis64, 0, 2, "invalid split axis");
                        int64_t lo_c = pts.pts[static_cast<size_t>(idx)][axis].lo;
                        int64_t hi_c = pts.pts[static_cast<size_t>(idx)][axis].hi;
                        verify_check(lo_c < cut && cut < hi_c, "split cut outside contracted box interval");
                        BoxState left_bs = pts;
                        BoxState right_bs = pts;
                        left_bs.pts[static_cast<size_t>(idx)][axis].hi = cut;
                        right_bs.pts[static_cast<size_t>(idx)][axis].lo = cut;
                        ++out.counts.split;
                        top_todo.push_back(PreorderAction{PreorderActKind::AfterLeftChild, act.depth + 1, right_bs});
                        top_todo.push_back(PreorderAction{PreorderActKind::VerifyNode, act.depth + 1, left_bs});
                    }
                }

                s.skip_ws();
                int sep = s.get();
                if (sep == '}') {
                    flush_batch();
                    break;
                }
                if (sep == ',') continue;
                throw VerifyError("Expected ',' or '}' in streamed nontrivial object");
            }
        }
    }

    // Verify all implicit depth-0 interval roots (`!seen_key[r_idx]`, e.g. T1 deleted root!)
    if (n_threads <= 1) {
        for (size_t r_idx = 0; r_idx < n_roots; ++r_idx) {
            if (seen_key[r_idx]) continue;
            BoxState pts;
            bool non_empty = propagate_exact_pure_int(compact_roots.materialize(r_idx), expected_lo, U2, pts);
            verify_check(!non_empty, "unexcluded interval leaf at root " + std::to_string(r_idx));
            ++out.counts.interval;
        }
    } else {
        std::string first_err;
        std::atomic<bool> had_err{false};
        uint64_t add_iv = 0;

        #pragma omp parallel num_threads(n_threads)
        {
            uint64_t loc_iv = 0;
            #pragma omp for schedule(static, 256)
            for (size_t r_idx = 0; r_idx < n_roots; ++r_idx) {
                if (had_err.load(std::memory_order_acquire) || seen_key[r_idx]) continue;
                BoxState pts;
                bool non_empty = propagate_exact_pure_int(compact_roots.materialize(r_idx), expected_lo, U2, pts);
                if (non_empty) {
                    #pragma omp critical
                    {
                        if (!had_err.load(std::memory_order_relaxed)) {
                            first_err = "unexcluded interval leaf at root " + std::to_string(r_idx);
                            had_err.store(true, std::memory_order_release);
                        }
                    }
                    continue;
                }
                ++loc_iv;
            }
            #pragma omp critical
            {
                add_iv += loc_iv;
            }
        }
        if (had_err.load(std::memory_order_acquire)) throw VerifyError(first_err);
        out.counts.interval += add_iv;
    }

    return out;
}

inline void verify_global_tree_counts_vs_header(
    const JsonArena& meta_ja,
    uint32_t gt_obj,
    const CompactSpec008Roots& roots,
    const VerifyReplaySummary& rep
) {
    auto req_u64 = [&](uint32_t obj, std::string_view k) -> uint64_t {
        int64_t v = meta_ja.as_int64(meta_ja.req_key(obj, k));
        verify_check(v >= 0, "negative count in global_tree header");
        return static_cast<uint64_t>(v);
    };

    verify_check(req_u64(gt_obj, "total_cliques") == roots.total_cliques,
                 "global_tree total_cliques mismatch");
    verify_check(req_u64(gt_obj, "v4_canonical_cliques") == roots.v4_canonical_cliques,
                 "global_tree v4_canonical_cliques mismatch");
    verify_check(req_u64(gt_obj, "roots") == roots.size(),
                 "global_tree roots count mismatch");
    verify_check(req_u64(gt_obj, "nontrivial_count") == rep.nontrivial_len,
                 "global_tree nontrivial_count mismatch");

    uint64_t total_leaves = rep.counts.total_leaves();
    verify_check(total_leaves == roots.size() + rep.counts.split,
                 "partition identity leaves == roots + splits failed");
    verify_check(req_u64(gt_obj, "total_leaves") == total_leaves,
                 "global_tree total_leaves mismatch");
    verify_check(meta_ja.as_int64(meta_ja.req_key(gt_obj, "depth")) == rep.counts.max_depth,
                 "global_tree depth mismatch");

    uint32_t cnt_obj = meta_ja.req_key(gt_obj, "counts");
    verify_check(req_u64(cnt_obj, "interval") == rep.counts.interval &&
                 req_u64(cnt_obj, "cone") == rep.counts.cone &&
                 req_u64(cnt_obj, "dual") == rep.counts.dual &&
                 req_u64(cnt_obj, "local") == rep.counts.local &&
                 req_u64(cnt_obj, "split") == rep.counts.split,
                 "global_tree per-type counts mismatch");
    verify_check(rep.counts.local >= 1, "global_tree must contain at least 1 local leaf");
}

inline int cmd_verify(const std::string& cert_path, int n_threads, const std::string& json_out_path) {
    auto t0 = Clock::now();
    const std::set<std::string> allowed_top_keys = {
        "schema", "theorem", "n", "k_free", "core_algebra", "local_frames", "global_tree"
    };
    const std::set<std::string> allowed_gt_keys = {
        "n", "grid_U", "nx", "ny", "ymax_num", "ymax_den", "lower_squared_grid",
        "v4_canonical_mode", "root_pre_sweeps", "total_cliques", "v4_canonical_cliques",
        "roots", "nontrivial_count", "total_leaves", "depth", "counts", "nontrivial"
    };

    JsonByteStream s(cert_path);
    s.expect_char('{');
    std::string meta_json = "{";
    bool top_first = true;
    bool saw_schema = false, saw_n = false, saw_k = false, saw_core = false, saw_frames = false;
    bool saw_gt = false, saw_nt = false;
    bool verified_in_pass1 = false;

    Spec008VerifiedHeader hdr{};
    CompactSpec008Roots roots{};
    VerifyReplaySummary rep{};
    std::string raw_key, key;

    s.skip_ws();
    verify_check(s.peek() != '}', "Empty certificate JSON object");
    while (true) {
        raw_key.clear();
        s.read_string_token(&raw_key, &key);
        verify_check(allowed_top_keys.count(key) > 0, "Unknown top-level key in certificate: " + key);
        s.expect_char(':');

        if (key == "global_tree") {
            verify_check(!saw_gt, "Duplicate global_tree key");
            saw_gt = true;
            if (!top_first) meta_json.push_back(',');
            top_first = false;
            meta_json += raw_key;
            meta_json += ":{";
            s.expect_char('{');
            bool gt_first = true;
            bool saw_pre_hdrs = false;
            int gt_pre_cnt = 0;
            s.skip_ws();
            verify_check(s.peek() != '}', "Empty global_tree JSON object");
            while (true) {
                std::string gk_raw, gk;
                s.read_string_token(&gk_raw, &gk);
                verify_check(allowed_gt_keys.count(gk) > 0, "Unknown global_tree key: " + gk);
                s.expect_char(':');
                if (!gt_first) meta_json.push_back(',');
                gt_first = false;
                meta_json += gk_raw;
                meta_json.push_back(':');

                if (gk == "nontrivial") {
                    verify_check(!saw_nt, "Duplicate nontrivial key");
                    saw_nt = true;
                    meta_json += "{}";
                    if (saw_schema && saw_n && saw_k && saw_core && saw_frames && saw_pre_hdrs) {
                        std::string snap = meta_json + "}}";
                        JsonArena snap_ja;
                        snap_ja.parse(std::move(snap));
                        uint32_t snap_gt = snap_ja.req_key(snap_ja.root, "global_tree");
                        hdr = verify_spec008_header_and_frames(snap_ja, snap_ja.root, snap_gt, true);
                        roots = enumerate_spec008_roots_compact(hdr, n_threads);
                        rep = stream_verify_spec008_nontrivial(
                            s, roots, hdr.frames, hdr.L_n, hdr.U, hdr.U2, n_threads
                        );
                        verified_in_pass1 = true;
                    } else {
                        s.skip_ws();
                        verify_check(s.peek() == '{', "nontrivial must be JSON object");
                        s.scan_value(nullptr);
                    }
                } else {
                    if (gk == "n" || gk == "grid_U" || gk == "nx" || gk == "ny" ||
                        gk == "ymax_num" || gk == "ymax_den" || gk == "lower_squared_grid" ||
                        gk == "v4_canonical_mode" || gk == "root_pre_sweeps") {
                        ++gt_pre_cnt;
                        if (gt_pre_cnt >= 9) saw_pre_hdrs = true;
                    }
                    s.scan_value(&meta_json);
                }

                s.skip_ws();
                int gsep = s.get();
                if (gsep == ',') continue;
                if (gsep == '}') break;
                throw VerifyError("Expected ',' or '}' in global_tree");
            }
            meta_json.push_back('}');
        } else {
            if (key == "schema") saw_schema = true;
            if (key == "n") saw_n = true;
            if (key == "k_free") saw_k = true;
            if (key == "core_algebra") saw_core = true;
            if (key == "local_frames") saw_frames = true;
            if (!top_first) meta_json.push_back(',');
            top_first = false;
            meta_json += raw_key;
            meta_json.push_back(':');
            s.scan_value(&meta_json);
        }

        s.skip_ws();
        int sep = s.get();
        if (sep == ',') continue;
        if (sep == '}') {
            meta_json.push_back('}');
            break;
        }
        throw VerifyError("Expected ',' or '}' in certificate root object");
    }
    s.skip_ws();
    verify_check(s.eof(), "Trailing garbage after certificate JSON root");
    s.close_checked();
    verify_check(saw_gt && saw_nt, "Missing global_tree or nontrivial");

    JsonArena meta_ja;
    meta_ja.parse(std::move(meta_json));
    strict_validate_json_arena_clean(meta_ja);
    uint32_t gt_obj = meta_ja.req_key(meta_ja.root, "global_tree");

    if (!verified_in_pass1) {
        hdr = verify_spec008_header_and_frames(meta_ja, meta_ja.root, gt_obj, true);
        roots = enumerate_spec008_roots_compact(hdr, n_threads);
        // Second pass streams nontrivial directly
        JsonByteStream s2(cert_path);
        s2.expect_char('{');
        while (true) {
            std::string k2;
            s2.read_string_token(nullptr, &k2);
            s2.expect_char(':');
            if (k2 == "global_tree") {
                s2.expect_char('{');
                while (true) {
                    std::string gk2;
                    s2.read_string_token(nullptr, &gk2);
                    s2.expect_char(':');
                    if (gk2 == "nontrivial") {
                        rep = stream_verify_spec008_nontrivial(
                            s2, roots, hdr.frames, hdr.L_n, hdr.U, hdr.U2, n_threads
                        );
                    } else {
                        s2.scan_value(nullptr);
                    }
                    s2.skip_ws();
                    int gs2 = s2.get();
                    if (gs2 == ',') continue;
                    if (gs2 == '}') break;
                    throw VerifyError("Expected ',' or '}' in global_tree pass 2");
                }
            } else {
                s2.scan_value(nullptr);
            }
            s2.skip_ws();
            int sp2 = s2.get();
            if (sp2 == ',') continue;
            if (sp2 == '}') break;
            throw VerifyError("Expected ',' or '}' in pass 2");
        }
        s2.close_checked();
    }

    verify_global_tree_counts_vs_header(meta_ja, gt_obj, roots, rep);
    double wall_sec = elapsed_sec(t0, Clock::now());

    if (!json_out_path.empty()) {
        std::ofstream ofs(json_out_path);
        verify_check(static_cast<bool>(ofs), "Failed opening --json-out: " + json_out_path);
        ofs << std::fixed << std::setprecision(6);
        ofs << "{\n"
            << "  \"status\": \"PASS\",\n"
            << "  \"n\": " << hdr.n << ",\n"
            << "  \"threads\": " << n_threads << ",\n"
            << "  \"L_n\": " << hdr.L_n << ",\n"
            << "  \"min_active_degree\": " << hdr.min_active_degree << ",\n"
            << "  \"k3_unit_triangles\": " << hdr.k3_unit_triangles << ",\n"
            << "  \"total_cliques\": " << roots.total_cliques << ",\n"
            << "  \"v4_canonical_cliques\": " << roots.v4_canonical_cliques << ",\n"
            << "  \"roots\": " << roots.size() << ",\n"
            << "  \"nontrivial_count\": " << rep.nontrivial_len << ",\n"
            << "  \"total_leaves\": " << rep.counts.total_leaves() << ",\n"
            << "  \"depth\": " << rep.counts.max_depth << ",\n"
            << "  \"counts\": {\n"
            << "    \"interval\": " << rep.counts.interval << ",\n"
            << "    \"cone\": " << rep.counts.cone << ",\n"
            << "    \"dual\": " << rep.counts.dual << ",\n"
            << "    \"local\": " << rep.counts.local << ",\n"
            << "    \"split\": " << rep.counts.split << "\n"
            << "  },\n"
            << "  \"local_leaves_by_frame\": [";
        for (size_t fi = 0; fi < hdr.frames.size(); ++fi) {
            if (fi) ofs << ", ";
            ofs << rep.local_by_frame[fi];
        }
        ofs << "],\n"
            << "  \"elapsed_sec\": " << wall_sec << ",\n"
            << "  \"self_reported_peak_rss_mib\": " << get_peak_rss_mib() << "\n"
            << "}\n";
    }

    std::cout << "PASS\n";
    return 0;
}

// ---------------------------------------------------------------------------
// 8. Exact B&B Certificate Generator (`cert_engine generate`) + Huang Non-Exclusion
// ---------------------------------------------------------------------------

inline bool point_enclosure_matches_box(const std::vector<PtBox>& mov_pts, const BoxState& st) {
    const int m = static_cast<int>(mov_pts.size());
    verify_check(m == st.n - 2, "mov_pts size mismatch");
    std::array<uint32_t, MAX_N> cand{};
    for (int i = 0; i < m; ++i) {
        uint32_t mask = 0U;
        for (int b = 0; b < m; ++b) {
            const PtBox& pb = st.pts[b + 2];
            if (!(mov_pts[i].x.hi < pb.x.lo || mov_pts[i].x.lo > pb.x.hi ||
                  mov_pts[i].y.hi < pb.y.lo || mov_pts[i].y.lo > pb.y.hi)) {
                mask |= (1U << b);
            }
        }
        if (mask == 0U) return false;
        cand[i] = mask;
    }
    auto bt = [&](auto& self, int i, uint32_t used) -> bool {
        if (i == m) return true;
        uint32_t av = cand[i] & ~used;
        while (av) {
            int b = __builtin_ctz(av);
            av &= (av - 1U);
            if (self(self, i + 1, used | (1U << b))) return true;
        }
        return false;
    };
    return bt(bt, 0, 0U);
}

struct NonExclusionAudit {
    int frames_tested = 0;
    int placements_tested = 0;
    int canonical_roots_hit = 0;
    int local_terminal_branches = 0;
    int false_exclusions = 0;
};

inline NonExclusionAudit verify_huang_non_exclusion_arenas(
    const Spec008VerifiedHeader& hdr,
    const CompactSpec008Roots& roots,
    const std::vector<ProofTreeArena>& arenas
) {
    NonExclusionAudit sum{};
    sum.frames_tested = static_cast<int>(hdr.frames.size());
    const BigRat u_rat(hdr.U);

    std::unordered_map<uint32_t, size_t> mask_to_idx;
    mask_to_idx.reserve(roots.size() * 2);
    for (size_t i = 0; i < roots.size(); ++i) {
        mask_to_idx[roots.root_masks[i]] = i;
    }

    const int m_pool = static_cast<int>(roots.pool_boxes.size());
    std::set<size_t> distinct_roots_hit;

    for (size_t fi = 0; fi < hdr.frames.size(); ++fi) {
        const Spec008Frame& sf = hdr.frames[fi];
        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                ++sum.placements_tested;
                const auto& tq_mov = sf.tilde_Q_mov[sx][sy];
                std::vector<PtBox> mov_pts(static_cast<size_t>(hdr.k_free));
                for (int t = 0; t < hdr.k_free; ++t) {
                    const auto& [qx, qy] = tq_mov[t];
                    mov_pts[t] = PtBox{
                        Seg{floor_bigrat_i64(qx.lo * u_rat), ceil_bigrat_i64(qx.hi * u_rat)},
                        Seg{floor_bigrat_i64(qy.lo * u_rat), ceil_bigrat_i64(qy.hi * u_rat)}
                    };
                }

                // Enumerate all pool cell subsets intersecting mov_pts (normally 1, >1 only on exact cell boundary)
                std::vector<uint32_t> cell_cands(static_cast<size_t>(hdr.k_free), 0U);
                for (int t = 0; t < hdr.k_free; ++t) {
                    for (int pos = 0; pos < m_pool; ++pos) {
                        const auto& cb = roots.pool_boxes[pos];
                        if (cb.x_lo <= mov_pts[t].x.hi && mov_pts[t].x.lo <= cb.x_hi &&
                            cb.y_lo <= mov_pts[t].y.hi && mov_pts[t].y.lo <= cb.y_hi) {
                            cell_cands[t] |= (1U << pos);
                        }
                    }
                }

                std::vector<uint32_t> raw_masks;
                auto collect_masks = [&](auto& self, int t, uint32_t used) -> void {
                    if (t == hdr.k_free) {
                        raw_masks.push_back(used);
                        return;
                    }
                    uint32_t av = cell_cands[t] & ~used;
                    while (av) {
                        uint32_t lsb = av & (~av + 1U);
                        av ^= lsb;
                        self(self, t + 1, used | lsb);
                    }
                };
                collect_masks(collect_masks, 0, 0U);
                if (raw_masks.empty()) {
                    ++sum.false_exclusions;
                    continue;
                }

                int placement_local_hits = 0;
                for (uint32_t rmask : raw_masks) {
                    // Canonicalize rmask under V_4 min_lex
                    uint32_t m_rx = apply_perm_mask32(rmask, roots.rx_pos.data());
                    uint32_t m_ry = apply_perm_mask32(rmask, roots.ry_pos.data());
                    uint32_t m_rxy = apply_perm_mask32(rmask, roots.rxy_pos.data());

                    uint32_t best_m = rmask;
                    int op_sx = 0, op_sy = 0;
                    auto consider = [&](uint32_t cand_m, int csx, int csy) {
                        if (!lex_le_mask32(best_m, cand_m)) {
                            best_m = cand_m;
                            op_sx = csx;
                            op_sy = csy;
                        }
                    };
                    consider(m_rx, 1, 0);
                    consider(m_ry, 0, 1);
                    consider(m_rxy, 1, 1);

                    auto it = mask_to_idx.find(best_m);
                    if (it == mask_to_idx.end()) {
                        ++sum.false_exclusions;
                        continue;
                    }
                    size_t r_idx = it->second;
                    distinct_roots_hit.insert(r_idx);

                    const auto& canon_tq = sf.tilde_Q_mov[sx ^ op_sx][sy ^ op_sy];
                    std::vector<PtBox> canon_pts(static_cast<size_t>(hdr.k_free));
                    for (int t = 0; t < hdr.k_free; ++t) {
                        canon_pts[t] = PtBox{
                            Seg{floor_bigrat_i64(canon_tq[t].first.lo * u_rat),
                                ceil_bigrat_i64(canon_tq[t].first.hi * u_rat)},
                            Seg{floor_bigrat_i64(canon_tq[t].second.lo * u_rat),
                                ceil_bigrat_i64(canon_tq[t].second.hi * u_rat)}
                        };
                    }

                    BoxState root_box = roots.materialize(r_idx);
                    if (!point_enclosure_matches_box(canon_pts, root_box)) {
                        ++sum.false_exclusions;
                        continue;
                    }

                    const ProofTreeArena& ar = arenas[r_idx];
                    struct Item { BoxState box; uint32_t nid; };
                    std::vector<Item> st_vec = {Item{root_box, ar.root_id}};
                    while (!st_vec.empty()) {
                        Item cur = st_vec.back();
                        st_vec.pop_back();
                        BoxState pts;
                        if (!propagate_exact_pure_int(cur.box, hdr.L_n, hdr.U2, pts) ||
                            !point_enclosure_matches_box(canon_pts, pts)) {
                            ++sum.false_exclusions;
                            continue;
                        }
                        const CertNode& nd = ar.nodes[cur.nid];
                        if (nd.op == CertOp::Local) {
                            ++placement_local_hits;
                            ++sum.local_terminal_branches;
                        } else if (nd.op == CertOp::Split) {
                            BoxState lbs = pts;
                            BoxState rbs = pts;
                            lbs.pts[nd.a_or_f][nd.sx_or_ax].hi = nd.i0;
                            rbs.pts[nd.a_or_f][nd.sx_or_ax].lo = nd.i0;
                            if (point_enclosure_matches_box(canon_pts, lbs)) {
                                st_vec.push_back(Item{lbs, nd.sub0});
                            }
                            if (point_enclosure_matches_box(canon_pts, rbs)) {
                                st_vec.push_back(Item{rbs, nd.sub1});
                            }
                        } else {
                            ++sum.false_exclusions;
                        }
                    }
                }
                if (placement_local_hits == 0) ++sum.false_exclusions;
            }
        }
    }
    sum.canonical_roots_hit = static_cast<int>(distinct_roots_hit.size());
    return sum;
}

class GzBufferedWriter {
public:
    explicit GzBufferedWriter(const std::string& path) : path_(path) {
        gz_ = gzopen(path.c_str(), "wb6");
        verify_check(gz_ != nullptr, "gzopen for write failed: " + path);
        gzbuffer(gz_, 1 << 18);
        buf_.reserve(1 << 20);
    }

    ~GzBufferedWriter() {
        if (gz_ != nullptr) {
            gzclose(gz_);
            gz_ = nullptr;
        }
    }

    void write_sv(std::string_view sv) {
        if (buf_.size() + sv.size() > (1U << 20)) {
            flush();
        }
        if (sv.size() > (1U << 20)) {
            raw_write(sv.data(), sv.size());
        } else {
            buf_.append(sv.data(), sv.size());
        }
    }

    void write_ch(char c) {
        if (buf_.size() >= (1U << 20)) flush();
        buf_.push_back(c);
    }

    void write_i64(int64_t v) {
        char tmp[32];
        auto [ptr, ec] = std::to_chars(tmp, tmp + sizeof(tmp), v);
        verify_check(ec == std::errc(), "to_chars failed");
        write_sv(std::string_view(tmp, static_cast<size_t>(ptr - tmp)));
    }

    void write_u64(uint64_t v) {
        char tmp[32];
        auto [ptr, ec] = std::to_chars(tmp, tmp + sizeof(tmp), v);
        verify_check(ec == std::errc(), "to_chars failed");
        write_sv(std::string_view(tmp, static_cast<size_t>(ptr - tmp)));
    }

    void close_checked() {
        flush();
        if (gz_ != nullptr) {
            gzFile g = gz_;
            gz_ = nullptr;
            int rc = gzclose(g);
            verify_check(rc == Z_OK, "gzclose failed on write: " + path_);
        }
    }

private:
    void flush() {
        if (!buf_.empty()) {
            raw_write(buf_.data(), buf_.size());
            buf_.clear();
        }
    }

    void raw_write(const char* p, size_t len) {
        size_t off = 0;
        while (off < len) {
            unsigned int chunk = static_cast<unsigned int>(std::min<size_t>(len - off, 1U << 24));
            int w = gzwrite(gz_, p + off, chunk);
            verify_check(w == static_cast<int>(chunk), "gzwrite error on " + path_);
            off += chunk;
        }
    }

    std::string path_;
    gzFile gz_ = nullptr;
    std::string buf_;
};

inline void serialize_arena_preorder_to_gz(
    const ProofTreeArena& ar,
    GzBufferedWriter& gw
) {
    enum class EmitAct : uint8_t { Node = 0, CommaRight = 1, CloseArr = 2 };
    struct Item { EmitAct act; uint32_t nid; };
    std::vector<Item> st;
    st.reserve(128);
    st.push_back(Item{EmitAct::Node, ar.root_id});

    while (!st.empty()) {
        Item cur = st.back();
        st.pop_back();
        if (cur.act == EmitAct::CloseArr) {
            gw.write_ch(']');
            continue;
        }
        if (cur.act == EmitAct::CommaRight) {
            gw.write_ch(',');
            st.push_back(Item{EmitAct::CloseArr, 0});
            st.push_back(Item{EmitAct::Node, cur.nid});
            continue;
        }
        const CertNode& nd = ar.nodes[cur.nid];
        if (nd.op == CertOp::Interval) {
            gw.write_ch('0');
        } else if (nd.op == CertOp::Cone) {
            gw.write_sv("[\"C\",");
            gw.write_i64(nd.a_or_f);
            gw.write_ch(',');
            gw.write_i64(nd.i0);
            gw.write_ch(',');
            gw.write_i64(nd.i1);
            gw.write_ch(']');
        } else if (nd.op == CertOp::Farkas) {
            gw.write_sv("[\"F\",[");
            for (uint32_t k = 0; k < nd.sub1; ++k) {
                if (k > 0) gw.write_ch(',');
                const FarkasPair& fp = ar.farkas_pool[nd.sub0 + k];
                gw.write_ch('[');
                gw.write_i64(fp.code);
                gw.write_ch(',');
                gw.write_i64(fp.w);
                gw.write_ch(']');
            }
            gw.write_sv("]]");
        } else if (nd.op == CertOp::Local) {
            gw.write_sv("[\"L\",[");
            gw.write_i64(nd.a_or_f);
            gw.write_ch(',');
            gw.write_i64(nd.sx_or_ax);
            gw.write_ch(',');
            gw.write_i64(nd.sy);
            gw.write_sv("],[");
            for (uint8_t s = 0; s < nd.n_core; ++s) {
                if (s > 0) gw.write_ch(',');
                gw.write_i64(nd.labels[s]);
            }
            gw.write_sv("]]");
        } else if (nd.op == CertOp::Split) {
            gw.write_ch('[');
            gw.write_i64(nd.a_or_f);
            gw.write_ch(',');
            gw.write_i64(nd.sx_or_ax);
            gw.write_ch(',');
            gw.write_i64(nd.i0);
            gw.write_ch(',');
            st.push_back(Item{EmitAct::CommaRight, nd.sub1});
            st.push_back(Item{EmitAct::Node, nd.sub0});
        }
    }
}

inline int cmd_generate(
    const std::string& header_path,
    const std::string& out_cert_gz_path,
    const std::string& summary_out_path,
    int n_threads,
    uint64_t b_cap_per_root,
    uint64_t max_total_leaves,
    double max_wall_sec
) {
    auto t0 = Clock::now();
    std::string header_raw = p103::read_raw_or_gzip_file(header_path);
    JsonArena h_ja;
    h_ja.parse(std::string(header_raw));
    Spec008VerifiedHeader hdr = verify_spec008_header_and_frames(h_ja, h_ja.root, 0, false);

    // Extract exact verbatim compact JSON slices for theorem, core_algebra, local_frames
    auto extract_top_member = [&](std::string_view target_key) -> std::string {
        JsonByteStream bs(header_path);
        bs.expect_char('{');
        std::string key;
        while (true) {
            bs.read_string_token(nullptr, &key);
            bs.expect_char(':');
            if (key == target_key) {
                std::string val;
                bs.scan_value(&val);
                return val;
            }
            bs.scan_value(nullptr);
            bs.skip_ws();
            int sep = bs.get();
            if (sep == ',') continue;
            if (sep == '}') break;
            throw VerifyError("Malformed header JSON while extracting " + std::string(target_key));
        }
        throw VerifyError("Missing header key: " + std::string(target_key));
    };
    std::string theorem_json = extract_top_member("theorem");
    std::string core_json = extract_top_member("core_algebra");
    std::string frames_json = extract_top_member("local_frames");

    auto t_enum0 = Clock::now();
    CompactSpec008Roots roots = enumerate_spec008_roots_compact(hdr, n_threads);
    double enum_sec = elapsed_sec(t_enum0, Clock::now());
    const size_t nr = roots.size();

    std::vector<ProofTreeArena> arenas(nr);
    std::vector<uint64_t> root_leaves(nr, 0);
    std::vector<int> root_depths(nr, 0);
    TreeCounts prod_counts{};
    std::array<uint64_t, 16> local_by_frame{};
    uint64_t lp_inf = 0, lp_ver = 0;

    auto t_prod0 = Clock::now();
    std::vector<std::pair<int64_t, size_t>> non_d0;

    #pragma omp parallel num_threads(n_threads)
    {
        std::vector<std::pair<int64_t, size_t>> loc_todo;
        uint64_t loc_d0_iv = 0;
        #pragma omp for schedule(static, 256)
        for (size_t i = 0; i < nr; ++i) {
            BoxState rbox = roots.materialize(i);
            BoxState bs;
            if (!propagate_exact_pure_int(rbox, hdr.L_n, hdr.U2, bs)) {
                arenas[i].nodes.push_back(CertNode{CertOp::Interval});
                arenas[i].root_id = 0;
                root_leaves[i] = 1;
                root_depths[i] = 0;
                ++loc_d0_iv;
            } else {
                int64_t perim = 0;
                for (int p = 2; p < bs.n; ++p) {
                    perim += (bs.pts[p].x.hi - bs.pts[p].x.lo) + (bs.pts[p].y.hi - bs.pts[p].y.lo);
                }
                loc_todo.emplace_back(perim, i);
            }
        }
        #pragma omp critical
        {
            prod_counts.interval += loc_d0_iv;
            non_d0.insert(non_d0.end(), loc_todo.begin(), loc_todo.end());
        }
    }

    std::sort(non_d0.begin(), non_d0.end(), [](const auto& a, const auto& b) {
        if (a.first != b.first) return a.first > b.first;
        return a.second < b.second;
    });

    std::atomic<uint64_t> live_total_leaves{prod_counts.interval};
    std::atomic<uint64_t> n_capped_roots{0};
    std::atomic<uint64_t> n_unresolved_unit_boxes{0};
    std::atomic<bool> budget_exceeded{false};
    std::string budget_reason;
    int64_t min_split_width_all = INT64_MAX;
    const std::vector<p103::OrientationTpl> empty_orients;

    #pragma omp parallel num_threads(n_threads)
    {
        HighsFarkasSolver lp_solver;
        TreeCounts loc_tc{};
        std::array<uint64_t, 16> loc_by_f{};
        uint64_t l_inf = 0, l_ver = 0;
        int64_t l_min_w = INT64_MAX;
        std::vector<FarkasPair> fcert;

        #pragma omp for schedule(dynamic, 1)
        for (size_t idx = 0; idx < non_d0.size(); ++idx) {
            if (budget_exceeded.load(std::memory_order_acquire)) continue;
            if (elapsed_sec(t0, Clock::now()) > max_wall_sec) {
                #pragma omp critical
                {
                    if (!budget_exceeded.load(std::memory_order_relaxed)) {
                        budget_reason = "wall_time_exceeded";
                        budget_exceeded.store(true, std::memory_order_release);
                    }
                }
                continue;
            }

            const size_t r_idx = non_d0[idx].second;
            ProofTreeArena& arena = arenas[r_idx];
            TreeCounts rc{};

            struct Pending {
                BoxState box;
                int depth;
                uint32_t parent_id;
                bool is_left;
            };
            std::vector<Pending> stack;
            stack.reserve(256);
            stack.push_back(Pending{roots.materialize(r_idx), 0, UINT32_MAX, false});

            auto attach = [&](uint32_t parent_id, bool is_left, uint32_t child_id) {
                if (parent_id == UINT32_MAX) arena.root_id = child_id;
                else if (is_left) arena.nodes[parent_id].sub0 = child_id;
                else arena.nodes[parent_id].sub1 = child_id;
            };

            while (!stack.empty()) {
                if (rc.total_leaves() + stack.size() > b_cap_per_root) {
                    n_capped_roots.fetch_add(1, std::memory_order_relaxed);
                    break;
                }
                Pending cur = stack.back();
                stack.pop_back();
                if (cur.depth > rc.max_depth) rc.max_depth = cur.depth;

                BoxState bs;
                if (!propagate_exact_pure_int(cur.box, hdr.L_n, hdr.U2, bs)) {
                    ++rc.interval;
                    uint32_t id = static_cast<uint32_t>(arena.nodes.size());
                    arena.nodes.push_back(CertNode{CertOp::Interval});
                    attach(cur.parent_id, cur.is_left, id);
                    continue;
                }

                Spec008LocalMatch lmatch;
                if (try_match_local_spec008(bs, hdr.frames, hdr.U, lmatch)) {
                    ++rc.local;
                    ++loc_by_f[static_cast<size_t>(lmatch.f_idx)];
                    uint32_t id = static_cast<uint32_t>(arena.nodes.size());
                    CertNode nd{};
                    nd.op = CertOp::Local;
                    nd.a_or_f = static_cast<uint8_t>(lmatch.f_idx);
                    nd.sx_or_ax = static_cast<uint8_t>(lmatch.sx);
                    nd.sy = static_cast<uint8_t>(lmatch.sy);
                    nd.n_core = static_cast<uint8_t>(lmatch.k_free);
                    for (int s = 0; s < lmatch.k_free; ++s) {
                        nd.labels[s] = static_cast<uint8_t>(lmatch.pi[s]);
                    }
                    arena.nodes.push_back(nd);
                    attach(cur.parent_id, cur.is_left, id);
                    continue;
                }

                ConeCert ccert;
                if (p103::try_cone_prune(bs, hdr.U, hdr.U2, ccert)) {
                    ++rc.cone;
                    uint32_t id = static_cast<uint32_t>(arena.nodes.size());
                    CertNode nd{};
                    nd.op = CertOp::Cone;
                    nd.a_or_f = static_cast<uint8_t>(ccert.a);
                    nd.i0 = ccert.hx;
                    nd.i1 = ccert.hy;
                    arena.nodes.push_back(nd);
                    attach(cur.parent_id, cur.is_left, id);
                    continue;
                }

                if (lp_solver.try_farkas(bs, hdr.L_n, hdr.U2, fcert, l_inf, l_ver)) {
                    ++rc.dual;
                    uint32_t off = static_cast<uint32_t>(arena.farkas_pool.size());
                    arena.farkas_pool.insert(arena.farkas_pool.end(), fcert.begin(), fcert.end());
                    uint32_t id = static_cast<uint32_t>(arena.nodes.size());
                    CertNode nd{};
                    nd.op = CertOp::Farkas;
                    nd.sub0 = off;
                    nd.sub1 = static_cast<uint32_t>(fcert.size());
                    arena.nodes.push_back(nd);
                    attach(cur.parent_id, cur.is_left, id);
                    continue;
                }

                SplitChoice sp = p103::choose_split_box(bs, empty_orients, false);
                if (sp.width < l_min_w) l_min_w = sp.width;
                if (sp.width <= 1) {
                    n_unresolved_unit_boxes.fetch_add(1, std::memory_order_relaxed);
                    continue;
                }

                int64_t lo_c = bs.pts[sp.pt_idx][sp.axis].lo;
                int64_t hi_c = bs.pts[sp.pt_idx][sp.axis].hi;
                int64_t cut = floor_midpoint(lo_c, hi_c);
                verify_check(lo_c < cut && cut < hi_c, "Invalid midpoint split");

                BoxState left_bs = bs;
                BoxState right_bs = bs;
                left_bs.pts[sp.pt_idx][sp.axis].hi = cut;
                right_bs.pts[sp.pt_idx][sp.axis].lo = cut;

                ++rc.split;
                uint32_t node_id = static_cast<uint32_t>(arena.nodes.size());
                CertNode nd{};
                nd.op = CertOp::Split;
                nd.a_or_f = static_cast<uint8_t>(sp.pt_idx);
                nd.sx_or_ax = static_cast<uint8_t>(sp.axis);
                nd.i0 = cut;
                arena.nodes.push_back(nd);
                attach(cur.parent_id, cur.is_left, node_id);

                stack.push_back(Pending{right_bs, cur.depth + 1, node_id, false});
                stack.push_back(Pending{left_bs, cur.depth + 1, node_id, true});
            }

            root_leaves[r_idx] = rc.total_leaves();
            root_depths[r_idx] = rc.max_depth;
            loc_tc.add(rc);
            uint64_t new_tot = live_total_leaves.fetch_add(rc.total_leaves(), std::memory_order_relaxed) + rc.total_leaves();
            if (new_tot > max_total_leaves) {
                #pragma omp critical
                {
                    if (!budget_exceeded.load(std::memory_order_relaxed)) {
                        budget_reason = "max_total_leaves_exceeded";
                        budget_exceeded.store(true, std::memory_order_release);
                    }
                }
            }
        }

        #pragma omp critical
        {
            prod_counts.add(loc_tc);
            for (size_t f = 0; f < 16; ++f) local_by_frame[f] += loc_by_f[f];
            lp_inf += l_inf;
            lp_ver += l_ver;
            if (l_min_w < min_split_width_all) min_split_width_all = l_min_w;
        }
    }
    double prod_sec = elapsed_sec(t_prod0, Clock::now());

    if (budget_exceeded.load(std::memory_order_acquire) ||
        n_capped_roots.load() > 0 ||
        n_unresolved_unit_boxes.load() > 0) {
        if (!summary_out_path.empty()) {
            std::ofstream ofs(summary_out_path);
            ofs << "{\n"
                << "  \"status\": \"DEFERRED\",\n"
                << "  \"n\": " << hdr.n << ",\n"
                << "  \"reason\": \"" << (budget_reason.empty() ? "capped_or_unit_box" : budget_reason) << "\",\n"
                << "  \"n_capped_roots\": " << n_capped_roots.load() << ",\n"
                << "  \"n_unresolved_unit_boxes\": " << n_unresolved_unit_boxes.load() << ",\n"
                << "  \"partial_total_leaves\": " << prod_counts.total_leaves() << ",\n"
                << "  \"elapsed_sec\": " << elapsed_sec(t0, Clock::now()) << "\n"
                << "}\n";
        }
        std::cerr << "DEFERRED: n=" << hdr.n << " (" << budget_reason
                  << ", capped=" << n_capped_roots.load()
                  << ", unit=" << n_unresolved_unit_boxes.load()
                  << ", leaves=" << prod_counts.total_leaves() << ")\n";
        return 3;
    }

    verify_check(prod_counts.total_leaves() == nr + prod_counts.split,
                 "Generator partition identity total_leaves == roots + splits failed");

    // Full-tree Huang A_n* non-exclusion stress audit across all frames x 4 V_4 orientations
    auto t_ne0 = Clock::now();
    NonExclusionAudit ne_audit = verify_huang_non_exclusion_arenas(hdr, roots, arenas);
    double ne_sec = elapsed_sec(t_ne0, Clock::now());
    verify_check(ne_audit.false_exclusions == 0, "Generator Huang A_n* non-exclusion check failed!");

    // Count nontrivial roots (arenas[i] is non-d0-interval iff !(nodes.size()==1 && nodes[0].op==Interval))
    std::vector<size_t> nt_indices;
    nt_indices.reserve(non_d0.size());
    for (size_t i = 0; i < nr; ++i) {
        const auto& ar = arenas[i];
        bool is_d0_iv = (ar.nodes.size() == 1 && ar.nodes[ar.root_id].op == CertOp::Interval);
        if (!is_d0_iv) nt_indices.push_back(i);
    }

    // Stream compact gzipped JSON certificate directly to disk
    auto t_wr0 = Clock::now();
    GzBufferedWriter gw(out_cert_gz_path);
    gw.write_sv("{\"schema\":\"erdos103_spec008_exact_certificate_v1\",\"theorem\":");
    gw.write_sv(theorem_json);
    gw.write_sv(",\"n\":");
    gw.write_i64(hdr.n);
    gw.write_sv(",\"k_free\":");
    gw.write_i64(hdr.k_free);
    gw.write_sv(",\"core_algebra\":");
    gw.write_sv(core_json);
    gw.write_sv(",\"local_frames\":");
    gw.write_sv(frames_json);
    gw.write_sv(",\"global_tree\":{\"n\":");
    gw.write_i64(hdr.n);
    gw.write_sv(",\"grid_U\":");
    gw.write_i64(hdr.U);
    gw.write_sv(",\"nx\":");
    gw.write_i64(hdr.nx);
    gw.write_sv(",\"ny\":");
    gw.write_i64(hdr.ny);
    gw.write_sv(",\"ymax_num\":7,\"ymax_den\":8,\"lower_squared_grid\":");
    gw.write_i64(hdr.L_n);
    gw.write_sv(",\"v4_canonical_mode\":\"full_orbit_min_lex\",\"root_pre_sweeps\":");
    gw.write_i64(hdr.root_pre_sweeps);
    gw.write_sv(",\"total_cliques\":");
    gw.write_u64(roots.total_cliques);
    gw.write_sv(",\"v4_canonical_cliques\":");
    gw.write_u64(roots.v4_canonical_cliques);
    gw.write_sv(",\"roots\":");
    gw.write_u64(nr);
    gw.write_sv(",\"nontrivial_count\":");
    gw.write_u64(nt_indices.size());
    gw.write_sv(",\"total_leaves\":");
    gw.write_u64(prod_counts.total_leaves());
    gw.write_sv(",\"depth\":");
    gw.write_i64(prod_counts.max_depth);
    gw.write_sv(",\"counts\":{\"interval\":");
    gw.write_u64(prod_counts.interval);
    gw.write_sv(",\"cone\":");
    gw.write_u64(prod_counts.cone);
    gw.write_sv(",\"dual\":");
    gw.write_u64(prod_counts.dual);
    gw.write_sv(",\"local\":");
    gw.write_u64(prod_counts.local);
    gw.write_sv(",\"split\":");
    gw.write_u64(prod_counts.split);
    gw.write_sv("},\"nontrivial\":{");

    for (size_t k = 0; k < nt_indices.size(); ++k) {
        if (k > 0) gw.write_ch(',');
        size_t r_idx = nt_indices[k];
        gw.write_ch('"');
        gw.write_u64(r_idx);
        gw.write_sv("\":");
        serialize_arena_preorder_to_gz(arenas[r_idx], gw);
    }
    gw.write_sv("}}}");
    gw.close_checked();
    double write_sec = elapsed_sec(t_wr0, Clock::now());
    double total_sec = elapsed_sec(t0, Clock::now());

    // Top 10 roots by leaf count
    std::vector<size_t> top_ord(nr);
    std::iota(top_ord.begin(), top_ord.end(), 0);
    std::partial_sort(top_ord.begin(), top_ord.begin() + std::min<size_t>(10, nr), top_ord.end(),
                      [&](size_t a, size_t b) {
                          if (root_leaves[a] != root_leaves[b]) return root_leaves[a] > root_leaves[b];
                          return a < b;
                      });

    if (!summary_out_path.empty()) {
        std::ofstream ofs(summary_out_path);
        verify_check(static_cast<bool>(ofs), "Failed opening --summary-out: " + summary_out_path);
        ofs << std::fixed << std::setprecision(6);
        ofs << "{\n"
            << "  \"status\": \"CLOSED\",\n"
            << "  \"n\": " << hdr.n << ",\n"
            << "  \"threads_used\": " << n_threads << ",\n"
            << "  \"grid_U\": " << hdr.U << ",\n"
            << "  \"L_n\": " << hdr.L_n << ",\n"
            << "  \"total_cliques\": " << roots.total_cliques << ",\n"
            << "  \"v4_canonical_cliques\": " << roots.v4_canonical_cliques << ",\n"
            << "  \"roots\": " << nr << ",\n"
            << "  \"nontrivial_count\": " << nt_indices.size() << ",\n"
            << "  \"total_leaves\": " << prod_counts.total_leaves() << ",\n"
            << "  \"total_splits\": " << prod_counts.split << ",\n"
            << "  \"max_depth\": " << prod_counts.max_depth << ",\n"
            << "  \"n_capped_roots\": 0,\n"
            << "  \"n_unresolved_unit_boxes\": 0,\n"
            << "  \"min_split_width_grid_units\": " << (min_split_width_all == INT64_MAX ? 0 : min_split_width_all) << ",\n"
            << "  \"counts\": {\n"
            << "    \"interval\": " << prod_counts.interval << ",\n"
            << "    \"cone\": " << prod_counts.cone << ",\n"
            << "    \"dual\": " << prod_counts.dual << ",\n"
            << "    \"local\": " << prod_counts.local << ",\n"
            << "    \"split\": " << prod_counts.split << "\n"
            << "  },\n"
            << "  \"local_leaves_by_frame\": [";
        for (size_t fi = 0; fi < hdr.frames.size(); ++fi) {
            if (fi) ofs << ", ";
            ofs << local_by_frame[fi];
        }
        ofs << "],\n"
            << "  \"farkas_stats\": {\n"
            << "    \"n_lp_infeasible_attempts\": " << lp_inf << ",\n"
            << "    \"n_exact_int_verified\": " << lp_ver << ",\n"
            << "    \"farkas_recovery_rate\": " << (lp_inf > 0 ? static_cast<double>(lp_ver) / static_cast<double>(lp_inf) : 1.0) << "\n"
            << "  },\n"
            << "  \"huang_non_exclusion\": {\n"
            << "    \"frames_tested\": " << ne_audit.frames_tested << ",\n"
            << "    \"v4_placements_tested\": " << ne_audit.placements_tested << ",\n"
            << "    \"distinct_canonical_roots_hit\": " << ne_audit.canonical_roots_hit << ",\n"
            << "    \"local_terminal_branches\": " << ne_audit.local_terminal_branches << ",\n"
            << "    \"false_exclusions\": " << ne_audit.false_exclusions << "\n"
            << "  },\n"
            << "  \"timings_sec\": {\n"
            << "    \"root_enum_sec\": " << enum_sec << ",\n"
            << "    \"bnb_production_sec\": " << prod_sec << ",\n"
            << "    \"non_exclusion_audit_sec\": " << ne_sec << ",\n"
            << "    \"gzip_write_sec\": " << write_sec << ",\n"
            << "    \"total_generate_wall_sec\": " << total_sec << "\n"
            << "  },\n"
            << "  \"generator_peak_rss_mib\": " << get_peak_rss_mib() << ",\n"
            << "  \"top10_roots_by_leaves\": [\n";
        size_t n_top = std::min<size_t>(10, nr);
        for (size_t k = 0; k < n_top; ++k) {
            size_t ri = top_ord[k];
            ofs << "    {\"root_idx\": " << ri
                << ", \"leaves\": " << root_leaves[ri]
                << ", \"max_depth\": " << root_depths[ri] << "}"
                << (k + 1 < n_top ? "," : "") << "\n";
        }
        ofs << "  ]\n}\n";
    }

    std::cerr << "[cert_engine generate n=" << hdr.n << "] CLOSED 100% of " << nr
              << " roots! leaves=" << prod_counts.total_leaves()
              << ", splits=" << prod_counts.split
              << ", depth=" << prod_counts.max_depth
              << ", local=" << prod_counts.local
              << ", false_excl=" << ne_audit.false_exclusions << "/" << ne_audit.placements_tested
              << ", wall=" << total_sec << "s\n";
    return 0;
}

// ---------------------------------------------------------------------------
// 9. Native HiGHS Lemma 3.1 Positive-Span LP Helper (`cert_engine solve-lemma31-lp`)
// ---------------------------------------------------------------------------
// Solves min sum_e qf_e w_e s.t. A w = +/- e_m, w >= 0 using native HiGHS simplex
// so `build_exact_certs.py` requires ZERO third-party Python dependencies.

inline int cmd_solve_lemma31_lp(const std::string& in_path, const std::string& out_path) {
    JsonArena ja;
    ja.parse(p103::read_raw_or_gzip_file(in_path));
    uint32_t frames_in = ja.req_key(ja.root, "frames");
    int64_t weight_scale = ja.as_int64(ja.req_key(ja.root, "weight_scale"));
    verify_check(weight_scale > 0, "weight_scale must be > 0");

    std::ofstream ofs(out_path);
    verify_check(static_cast<bool>(ofs), "Failed opening " + out_path);
    ofs << "{\"frames_weights\":[";

    for (uint32_t fi = 0; fi < ja.arr_size(frames_in); ++fi) {
        if (fi > 0) ofs << ",";
        uint32_t f_obj = ja.arr_elem(frames_in, fi);
        int dim = static_cast<int>(ja.as_int64(ja.req_key(f_obj, "dim")));
        int m_edges = static_cast<int>(ja.as_int64(ja.req_key(f_obj, "num_edges")));
        uint32_t qf_arr = ja.req_key(f_obj, "qf");
        uint32_t A_arr = ja.req_key(f_obj, "A_matrix");
        verify_check(static_cast<int>(ja.arr_size(qf_arr)) == m_edges &&
                     static_cast<int>(ja.arr_size(A_arr)) == dim,
                     "LP frame matrix dimensions mismatch");

        std::vector<double> col_cost(static_cast<size_t>(m_edges));
        std::vector<double> col_lower(static_cast<size_t>(m_edges), 0.0);
        std::vector<double> col_upper(static_cast<size_t>(m_edges), kHighsInf);
        for (int e = 0; e < m_edges; ++e) {
            int64_t qv = ja.as_int64(ja.arr_elem(qf_arr, static_cast<uint32_t>(e)));
            // Small tie-breaking 1e-6 weight on qf==0 edges keeps multiplier magnitudes bounded
            col_cost[e] = (qv > 0) ? static_cast<double>(qv) : 1e-6;
        }

        std::vector<HighsInt> a_start(static_cast<size_t>(dim + 1), 0);
        std::vector<HighsInt> a_index;
        std::vector<double> a_value;
        for (int r = 0; r < dim; ++r) {
            a_start[r] = static_cast<HighsInt>(a_index.size());
            uint32_t row_id = ja.arr_elem(A_arr, static_cast<uint32_t>(r));
            verify_check(static_cast<int>(ja.arr_size(row_id)) == m_edges, "LP A row len != m_edges");
            for (int c = 0; c < m_edges; ++c) {
                BigRat v = req_strict_rat(ja, ja.arr_elem(row_id, static_cast<uint32_t>(c)));
                if (!v.is_zero()) {
                    // Convert exact rational to IEEE double strictly for LP heuristic solve
                    // (exact Lock 4 verification runs afterward in BigRat/Fraction!)
                    std::string dec_n, dec_d;
                    BigUInt scale = BigUInt::pow10(18);
                    auto [quo, _] = BigUInt::divmod(BigUInt::mul(v.num.mag, scale), v.den);
                    double val = 0.0, base = 1.0;
                    for (uint32_t limb : quo.limbs) {
                        val += static_cast<double>(limb) * base;
                        base *= 4294967296.0;
                    }
                    val /= 1e18;
                    if (v.num.sign < 0) val = -val;
                    a_index.push_back(static_cast<HighsInt>(c));
                    a_value.push_back(val);
                }
            }
        }
        a_start[dim] = static_cast<HighsInt>(a_index.size());

        Highs highs;
        highs.setOptionValue("output_flag", false);
        highs.setOptionValue("log_to_console", false);
        highs.setOptionValue("threads", 1);
        highs.setOptionValue("presolve", "off");
        highs.setOptionValue("primal_feasibility_tolerance", 1e-10);
        highs.setOptionValue("dual_feasibility_tolerance", 1e-10);

        ofs << "[";
        for (int dir = 0; dir < 2 * dim; ++dir) {
            if (dir > 0) ofs << ",";
            std::vector<double> rhs(static_cast<size_t>(dim), 0.0);
            rhs[dir / 2] = (dir % 2 == 0) ? 1.0 : -1.0;
            HighsStatus st = highs.passModel(
                static_cast<HighsInt>(m_edges), static_cast<HighsInt>(dim),
                static_cast<HighsInt>(a_index.size()),
                static_cast<HighsInt>(MatrixFormat::kRowwise),
                static_cast<HighsInt>(ObjSense::kMinimize), 0.0,
                col_cost.data(), col_lower.data(), col_upper.data(),
                rhs.data(), rhs.data(),
                a_start.data(), a_index.data(), a_value.data()
            );
            verify_check(st != HighsStatus::kError, "HiGHS passModel failed in Lemma 3.1 LP");
            highs.run();
            verify_check(highs.getModelStatus() == HighsModelStatus::kOptimal,
                         "Lemma 3.1 LP not optimal at frame " + std::to_string(fi) + " dir " + std::to_string(dir));
            const auto& sol = highs.getSolution().col_value;
            ofs << "[";
            for (int e = 0; e < m_edges; ++e) {
                if (e > 0) ofs << ",";
                double xv = sol[e];
                int64_t wi = (xv > 0.0) ? static_cast<int64_t>(std::llround(xv * static_cast<double>(weight_scale))) : 0;
                if (wi < 0) wi = 0;
                ofs << wi;
            }
            ofs << "]";
        }
        ofs << "]";
    }
    ofs << "]}\n";
    return 0;
}

}  // namespace spec008

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  cert_engine verify <cert.json.gz> [threads] [--json-out <stats.json>]\n"
                  << "  cert_engine generate --header <hdr.json> --out <cert.json.gz> [options]\n"
                  << "  cert_engine solve-lemma31-lp <in.json> <out.json>\n";
        return 2;
    }
    std::string subcmd = argv[1];
    try {
        if (subcmd == "verify") {
            p103::verify_check(argc >= 3, "verify requires <cert.json.gz>");
            std::string cert_path = argv[2];
            int threads = 1;
            std::string json_out;
            int idx = 3;
            if (idx < argc && argv[idx][0] != '-') {
                threads = std::stoi(argv[idx++]);
            }
            while (idx < argc) {
                std::string arg = argv[idx++];
                if (arg == "--json-out" && idx < argc) {
                    json_out = argv[idx++];
                } else if (arg == "--threads" && idx < argc) {
                    threads = std::stoi(argv[idx++]);
                } else {
                    throw p103::VerifyError("Unknown verify arg: " + arg);
                }
            }
            p103::verify_check(1 <= threads && threads <= 128, "threads out of range");
            return spec008::cmd_verify(cert_path, threads, json_out);
        }
        if (subcmd == "generate") {
            std::string hdr_p, out_p, sum_p;
#if defined(_OPENMP)
            int threads = std::min(18, omp_get_max_threads());
#else
            int threads = 1;
#endif
            uint64_t b_cap = 5000000ULL;
            uint64_t max_leaves = 5000000ULL;
            double max_wall_sec = 900.0;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--header" && i + 1 < argc) hdr_p = argv[++i];
                else if (arg == "--out" && i + 1 < argc) out_p = argv[++i];
                else if (arg == "--summary-out" && i + 1 < argc) sum_p = argv[++i];
                else if (arg == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
                else if (arg == "--b-cap" && i + 1 < argc) b_cap = std::stoull(argv[++i]);
                else if (arg == "--max-total-leaves" && i + 1 < argc) max_leaves = std::stoull(argv[++i]);
                else if (arg == "--max-wall-sec" && i + 1 < argc) max_wall_sec = std::stod(argv[++i]);
                else throw p103::VerifyError("Unknown generate arg: " + arg);
            }
            p103::verify_check(!hdr_p.empty() && !out_p.empty(), "generate requires --header and --out");
            return spec008::cmd_generate(hdr_p, out_p, sum_p, threads, b_cap, max_leaves, max_wall_sec);
        }
        if (subcmd == "solve-lemma31-lp") {
            p103::verify_check(argc == 4, "solve-lemma31-lp requires <in.json> <out.json>");
            return spec008::cmd_solve_lemma31_lp(argv[2], argv[3]);
        }
        throw p103::VerifyError("Unknown subcommand: " + subcmd);
    } catch (const std::exception& ex) {
        std::cerr << "REJECT: " << ex.what() << "\n";
        return 1;
    }
}
