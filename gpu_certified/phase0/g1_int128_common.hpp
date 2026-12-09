#pragma once
// Portable Host + CUDA Exact 128-Bit Integer Arithmetic & Kernel G1 Shared Inference
// Project 103 (research/103-gpu) — Spec 007 v11 Probe 0.4b (Gate P0-3A)
//
// Zero floating-point arithmetic enters any proof-critical or witness-emitting path.
// Shared verbatim between 18-core C++20 baseline (`probe04b_kernel_g1.cpp`) and
// native CUDA C++17 prescreener (`probe04b_kernel_g1.cu`).

#include <cstdint>

#if defined(__CUDACC__)
#define G1_HD __host__ __device__ __forceinline__
#else
#define G1_HD inline
#endif

namespace erdos103 {
namespace g1 {

constexpr int G1_N_POINTS = 13;
constexpr int G1_K_FREE = 11;
constexpr int G1_MAX_POOL = 32;
constexpr uint32_t G1_NUM_TUPLES = 2000000U;
constexpr uint64_t G1_RANK_SEED = 103013ULL;
constexpr int G1_MAX_STEPS_PER_TUPLE = 128;
constexpr int64_t G1_COORD_ABS_LIMIT = (1LL << 60);

// ---------------------------------------------------------------------------
// 1. Portable Exact 128-Bit Unsigned & Signed Integer Arithmetic
// ---------------------------------------------------------------------------

struct UInt128 {
    uint64_t hi;
    uint64_t lo;
};

struct Int128 {
    int64_t hi;
    uint64_t lo;
};

G1_HD constexpr UInt128 u128_from_u64(uint64_t x) {
    return UInt128{0ULL, x};
}

G1_HD constexpr Int128 s128_from_i64(int64_t x) {
    return Int128{x < 0 ? -1LL : 0LL, static_cast<uint64_t>(x)};
}

G1_HD UInt128 mul64_portable(uint64_t a, uint64_t b) {
    const uint64_t a_lo = a & 0xFFFFFFFFULL;
    const uint64_t a_hi = a >> 32;
    const uint64_t b_lo = b & 0xFFFFFFFFULL;
    const uint64_t b_hi = b >> 32;

    const uint64_t p0 = a_lo * b_lo;
    const uint64_t p1 = a_lo * b_hi;
    const uint64_t p2 = a_hi * b_lo;
    const uint64_t p3 = a_hi * b_hi;

    const uint64_t mid1 = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    const uint64_t lo = (p0 & 0xFFFFFFFFULL) | (mid1 << 32);
    const uint64_t hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid1 >> 32);
    return UInt128{hi, lo};
}

G1_HD UInt128 mul64(uint64_t a, uint64_t b) {
#if defined(__CUDA_ARCH__)
    return UInt128{__umul64hi(a, b), a * b};
#else
    return mul64_portable(a, b);
#endif
}

G1_HD UInt128 add128(UInt128 a, UInt128 b) {
    const uint64_t lo = a.lo + b.lo;
    const uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    const uint64_t hi = a.hi + b.hi + carry;
    return UInt128{hi, lo};
}

G1_HD UInt128 sub128(UInt128 a, UInt128 b) {
    const uint64_t borrow = (a.lo < b.lo) ? 1ULL : 0ULL;
    const uint64_t lo = a.lo - b.lo;
    const uint64_t hi = a.hi - b.hi - borrow;
    return UInt128{hi, lo};
}

G1_HD int cmp128(UInt128 a, UInt128 b) {
    if (a.hi != b.hi) {
        return (a.hi < b.hi) ? -1 : 1;
    }
    if (a.lo != b.lo) {
        return (a.lo < b.lo) ? -1 : 1;
    }
    return 0;
}

G1_HD Int128 sadd128(Int128 a, Int128 b) {
    const UInt128 u = add128(UInt128{static_cast<uint64_t>(a.hi), a.lo},
                             UInt128{static_cast<uint64_t>(b.hi), b.lo});
    return Int128{static_cast<int64_t>(u.hi), u.lo};
}

G1_HD Int128 ssub128(Int128 a, Int128 b) {
    const UInt128 u = sub128(UInt128{static_cast<uint64_t>(a.hi), a.lo},
                             UInt128{static_cast<uint64_t>(b.hi), b.lo});
    return Int128{static_cast<int64_t>(u.hi), u.lo};
}

G1_HD int scmp128(Int128 a, Int128 b) {
    if (a.hi != b.hi) {
        return (a.hi < b.hi) ? -1 : 1;
    }
    if (a.lo != b.lo) {
        return (a.lo < b.lo) ? -1 : 1;
    }
    return 0;
}

G1_HD uint64_t uabs64(int64_t x) {
    if (x >= 0) {
        return static_cast<uint64_t>(x);
    }
    return (~static_cast<uint64_t>(x)) + 1ULL;
}

G1_HD Int128 smul64(int64_t a, int64_t b) {
    const UInt128 mag = mul64(uabs64(a), uabs64(b));
    if ((a < 0) ^ (b < 0)) {
        const UInt128 neg = sub128(UInt128{0ULL, 0ULL}, mag);
        return Int128{static_cast<int64_t>(neg.hi), neg.lo};
    }
    return Int128{static_cast<int64_t>(mag.hi), mag.lo};
}

// Exact 64-bit integer floor(sqrt(x)) with zero floating-point reliance.
G1_HD uint64_t isqrt64_exact(uint64_t x) {
    if (x < 2ULL) {
        return x;
    }
    // Pure integer digit-by-digit / Newton seed from bit length:
    int shift = 0;
    uint64_t tmp = x;
    while (tmp >= (1ULL << 32)) {
        tmp >>= 32;
        shift += 16;
    }
    while (tmp >= (1ULL << 16)) {
        tmp >>= 16;
        shift += 8;
    }
    while (tmp >= (1ULL << 8)) {
        tmp >>= 8;
        shift += 4;
    }
    while (tmp >= 4ULL) {
        tmp >>= 2;
        shift += 1;
    }
    uint64_t r = 1ULL << (shift + 1);
    uint64_t r_next = (r + x / r) >> 1;
    while (r_next < r) {
        r = r_next;
        r_next = (r + x / r) >> 1;
    }
    return r;
}

// Exact 128-bit integer floor(sqrt(n)) in [0, 2^64 - 1] for all n in [0, 2^128 - 1].
// Uses zero floats and handles {UINT64_MAX, UINT64_MAX} without wraparound.
G1_HD uint64_t isqrt128(UInt128 n) {
    if (n.hi == 0ULL) {
        return isqrt64_exact(n.lo);
    }
    uint64_t lo = 1ULL << 32;
    uint64_t hi = 0xFFFFFFFFFFFFFFFFULL;
    uint64_t ans = lo;
    while (lo <= hi) {
        const uint64_t mid = lo + ((hi - lo) >> 1);
        const UInt128 sq = mul64(mid, mid);
        const int c = cmp128(sq, n);
        if (c <= 0) {
            ans = mid;
            if (mid == 0xFFFFFFFFFFFFFFFFULL) {
                break;
            }
            lo = mid + 1ULL;
        } else {
            hi = mid - 1ULL;
        }
    }
    return ans;
}

// Exact 128-bit outward ceiling ceil(sqrt(n)) as UInt128 (handles n == 0 -> 0
// and n > (2^64 - 1)^2 -> {1, 0} cleanly).
G1_HD UInt128 ceilsqrt128(UInt128 n) {
    if (n.hi == 0ULL && n.lo == 0ULL) {
        return UInt128{0ULL, 0ULL};
    }
    const uint64_t fl = isqrt128(n);
    const UInt128 sq = mul64(fl, fl);
    if (cmp128(sq, n) == 0) {
        return UInt128{0ULL, fl};
    }
    return add128(UInt128{0ULL, fl}, UInt128{0ULL, 1ULL});
}

// ---------------------------------------------------------------------------
// 2. Sealed n = 13 Grid Specifications & Witness Schema (`g1_contraction_v1`)
// ---------------------------------------------------------------------------

// Exact Huang (2026) Zenodo v1 (`ppl083_results.json`, SHA-256 d4a1cf9a...eb8f)
// Krawczyk-certified n = 13 squared diameter bracket:
//   z_13 in [99300357887730309050644953807958608283421 / 10^40,
//            99300357887730309050644953809958608283421 / 10^40]
// Both endpoints (and C# Newton radius 10^-26) yield identical floor(U^2 / z_13):
//   - 4x9  (U = 9 * 2^25 = 301,989,888): L_13 = 9,184,044,689,683,951
//   - 5x8  (U = 5 * 2^25 = 167,772,160): L_13 = 2,834,581,694,346,898
//   - 4x10 (U = 5 * 2^25 = 167,772,160): L_13 = 2,834,581,694,346,898

struct G1GridSpec {
    uint8_t grid_index;
    const char* name;
    const char* grid_id;
    int nx;
    int ny;
    int64_t U;
    uint64_t L13;
    int expected_valid_cells;
    int expected_incompat_pairs;
    uint64_t expected_c_m_11;
    uint64_t expected_stride;
};

static constexpr G1GridSpec G1_GRIDS[3] = {
    {0, "4x9", "n13_4x9_ymax_7_8", 4, 9, 9LL * (1LL << 25), 9184044689683951ULL, 30, 30, 54627300ULL, 27ULL},
    {1, "5x8", "n13_5x8_ymax_7_8", 5, 8, 5LL * (1LL << 25), 2834581694346898ULL, 32, 41, 129024480ULL, 64ULL},
    {2, "4x10", "n13_4x10_ymax_7_8", 4, 10, 5LL * (1LL << 25), 2834581694346898ULL, 32, 56, 129024480ULL, 64ULL},
};

enum G1RuleId : uint8_t {
    G1_RULE_NONE = 0,
    G1_RULE_NARROW_UPPER = 1,
    G1_RULE_NARROW_LOWER = 2,
    G1_RULE_CLIQUE_INCOMPAT = 3,
};

enum G1TerminalRule : uint8_t {
    G1_TERM_SURVIVED = 0,
    G1_TERM_GAP_GT_U2 = 1,
    G1_TERM_REACH_LT_L = 2,
    G1_TERM_EMPTY_INTERVAL = 3,
    G1_TERM_CLIQUE_INCOMPAT_PAIR = 4,
    G1_TERM_INVALID_OVERFLOW = 5,
};

struct alignas(8) G1Step {
    uint32_t k_int;
    uint8_t rule_id;
    uint8_t i;
    uint8_t j;
    uint8_t axis;
};

struct alignas(16) G1WitnessHeader {
    uint32_t box_id;
    uint32_t step_offset;
    uint16_t num_steps;
    uint8_t grid_id;
    uint8_t term_rule;
    uint8_t term_i;
    uint8_t term_j;
    uint16_t reserved;
};

struct CellBox {
    int64_t x_lo;
    int64_t x_hi;
    int64_t y_lo;
    int64_t y_hi;
};

// ---------------------------------------------------------------------------
// 3. Shared Bit-Exact Unranking, Pass-0 Clique Filter & 2-Sweep FBBT
// ---------------------------------------------------------------------------

G1_HD int64_t iv_gap(int64_t a0, int64_t a1, int64_t b0, int64_t b1) {
    int64_t g = 0;
    const int64_t d1 = a0 - b1;
    const int64_t d2 = b0 - a1;
    if (d1 > g) g = d1;
    if (d2 > g) g = d2;
    return g;
}

G1_HD int64_t iv_reach(int64_t a0, int64_t a1, int64_t b0, int64_t b1) {
    const int64_t d1 = a1 - b0;
    const int64_t d2 = b1 - a0;
    return (d1 >= d2) ? d1 : d2;
}

G1_HD bool cell_pair_possible(const CellBox& p, const CellBox& q, UInt128 L_u128, UInt128 U2_u128) {
    const int64_t nx = iv_gap(p.x_lo, p.x_hi, q.x_lo, q.x_hi);
    const int64_t ny = iv_gap(p.y_lo, p.y_hi, q.y_lo, q.y_hi);
    const UInt128 dmin2 = add128(mul64(static_cast<uint64_t>(nx), static_cast<uint64_t>(nx)),
                                 mul64(static_cast<uint64_t>(ny), static_cast<uint64_t>(ny)));
    if (cmp128(dmin2, U2_u128) > 0) {
        return false;
    }
    const int64_t fx = iv_reach(p.x_lo, p.x_hi, q.x_lo, q.x_hi);
    const int64_t fy = iv_reach(p.y_lo, p.y_hi, q.y_lo, q.y_hi);
    if (fx < 0 || fy < 0) {
        return false;
    }
    const UInt128 dmax2 = add128(mul64(static_cast<uint64_t>(fx), static_cast<uint64_t>(fx)),
                                 mul64(static_cast<uint64_t>(fy), static_cast<uint64_t>(fy)));
    return cmp128(dmax2, L_u128) >= 0;
}

// Standard lexicographic combinatorial unranking `unrank_lex(r_t, m, 11)`:
// Returns 32-bit bitmask of chosen pool indices and fills `out_v[0..10]` (`0 <= v_0 < ... < v_{10} < m`).
G1_HD uint32_t unrank_lex_11(uint64_t r, int m, const uint64_t binom[33][12], uint8_t out_v[11]) {
    uint32_t mask = 0U;
    int prev = -1;
    for (int s = 0; s < 11; ++s) {
        const int rem_slots = 10 - s;
        for (int v = prev + 1; v < m; ++v) {
            const uint64_t c = binom[m - 1 - v][rem_slots];
            if (r < c) {
                out_v[s] = static_cast<uint8_t>(v);
                mask |= (1U << v);
                prev = v;
                break;
            }
            r -= c;
        }
    }
    return mask;
}

G1_HD int popcount32(uint32_t x) {
#if defined(__CUDA_ARCH__)
    return __popc(x);
#else
    return __builtin_popcount(x);
#endif
}

G1_HD int ctz32(uint32_t x) {
#if defined(__CUDA_ARCH__)
    return __ffs(static_cast<int>(x)) - 1;
#else
    return __builtin_ctz(x);
#endif
}

// Extract `v[0..10]` in strictly increasing order from a popcount-11 bitmask.
G1_HD void unpack_mask_11(uint32_t mask, uint8_t out_v[11]) {
    for (int s = 0; s < 11; ++s) {
        const uint32_t lsb = mask & (~mask + 1U);
        out_v[s] = static_cast<uint8_t>(ctz32(lsb));
        mask ^= lsb;
    }
}

// Sealed Pass 0: scans pairs `0 <= a < b <= 10` in lex order against `compat` bitmask,
// emitting `CLIQUE_INCOMPAT(2 + a, 2 + b)` on the first failing pair.
G1_HD bool g1_pass0_clique_check(uint32_t mask, const uint32_t compat[32], uint8_t* out_pt_i, uint8_t* out_pt_j) {
    uint32_t rem = mask;
    for (int a = 0; a < 11; ++a) {
        const uint32_t lsb = rem & (~rem + 1U);
        const int va = ctz32(lsb);
        rem ^= lsb;
        const uint32_t bad = rem & (~compat[va]);
        if (bad != 0U) {
            const int vb = ctz32(bad);
            const uint32_t before_vb = rem & static_cast<uint32_t>((1ULL << vb) - 1ULL);
            const int b = a + 1 + popcount32(before_vb);
            *out_pt_i = static_cast<uint8_t>(2 + a);
            *out_pt_j = static_cast<uint8_t>(2 + b);
            return true;
        }
    }
    return false;
}

G1_HD bool coords_in_safe_range(int64_t a, int64_t b) {
    return a >= -G1_COORD_ABS_LIMIT && a <= G1_COORD_ABS_LIMIT &&
           b >= -G1_COORD_ABS_LIMIT && b <= G1_COORD_ABS_LIMIT;
}

// Sealed Passes 1-2: runs exactly 2 outer sweeps of `propagate_exact_int` over
// `i = 1..12, j = 0..i-1` in lex order applying `(GAP_GT_U2, REACH_LT_L, NARROW x_i, y_i, x_j, y_j)`
// in fixed order (halting early on convergence or contradiction) and emitting `g1_contraction_v1` steps.
G1_HD bool g1_passes12_propagate_2sweeps(
    const uint8_t tuple_v[11],
    const CellBox pool_boxes[32],
    int64_t U,
    UInt128 L_u128,
    UInt128 U2_u128,
    G1Step* step_buf,
    int max_steps,
    int* out_num_steps,
    uint8_t* out_term_rule,
    uint8_t* out_term_i,
    uint8_t* out_term_j
) {
    // boxes[p][axis][0=lo, 1=hi]
    int64_t boxes[13][2][2];
    boxes[0][0][0] = 0; boxes[0][0][1] = 0;
    boxes[0][1][0] = 0; boxes[0][1][1] = 0;
    boxes[1][0][0] = U; boxes[1][0][1] = U;
    boxes[1][1][0] = 0; boxes[1][1][1] = 0;
    for (int s = 0; s < 11; ++s) {
        const CellBox& cb = pool_boxes[tuple_v[s]];
        boxes[2 + s][0][0] = cb.x_lo;
        boxes[2 + s][0][1] = cb.x_hi;
        boxes[2 + s][1][0] = cb.y_lo;
        boxes[2 + s][1][1] = cb.y_hi;
    }

    int nsteps = 0;

    for (int sweep = 0; sweep < 2; ++sweep) {
        bool changed = false;
        for (int i = 1; i < 13; ++i) {
            for (int j = 0; j < i; ++j) {
                if (!coords_in_safe_range(boxes[i][0][0], boxes[i][0][1]) ||
                    !coords_in_safe_range(boxes[i][1][0], boxes[i][1][1]) ||
                    !coords_in_safe_range(boxes[j][0][0], boxes[j][0][1]) ||
                    !coords_in_safe_range(boxes[j][1][0], boxes[j][1][1])) {
                    *out_num_steps = nsteps;
                    *out_term_rule = G1_TERM_INVALID_OVERFLOW;
                    *out_term_i = static_cast<uint8_t>(i);
                    *out_term_j = static_cast<uint8_t>(j);
                    return true;
                }

                const int64_t nx = iv_gap(boxes[i][0][0], boxes[i][0][1], boxes[j][0][0], boxes[j][0][1]);
                const int64_t ny = iv_gap(boxes[i][1][0], boxes[i][1][1], boxes[j][1][0], boxes[j][1][1]);
                const UInt128 dmin2 = add128(mul64(static_cast<uint64_t>(nx), static_cast<uint64_t>(nx)),
                                             mul64(static_cast<uint64_t>(ny), static_cast<uint64_t>(ny)));
                if (cmp128(dmin2, U2_u128) > 0) {
                    *out_num_steps = nsteps;
                    *out_term_rule = G1_TERM_GAP_GT_U2;
                    *out_term_i = static_cast<uint8_t>(i);
                    *out_term_j = static_cast<uint8_t>(j);
                    return true;
                }

                const int64_t fx = iv_reach(boxes[i][0][0], boxes[i][0][1], boxes[j][0][0], boxes[j][0][1]);
                const int64_t fy = iv_reach(boxes[i][1][0], boxes[i][1][1], boxes[j][1][0], boxes[j][1][1]);
                if (fx < 0 || fy < 0) {
                    *out_num_steps = nsteps;
                    *out_term_rule = G1_TERM_INVALID_OVERFLOW;
                    *out_term_i = static_cast<uint8_t>(i);
                    *out_term_j = static_cast<uint8_t>(j);
                    return true;
                }
                const UInt128 dmax2 = add128(mul64(static_cast<uint64_t>(fx), static_cast<uint64_t>(fx)),
                                             mul64(static_cast<uint64_t>(fy), static_cast<uint64_t>(fy)));
                if (cmp128(dmax2, L_u128) < 0) {
                    *out_num_steps = nsteps;
                    *out_term_rule = G1_TERM_REACH_LT_L;
                    *out_term_i = static_cast<uint8_t>(i);
                    *out_term_j = static_cast<uint8_t>(j);
                    return true;
                }

                // Fixed order: NARROW x_i, y_i, x_j, y_j
                const int tgts[4] = {i, i, j, j};
                const int oths[4] = {j, j, i, i};
                const int axes[4] = {0, 1, 0, 1};

                for (int ord = 0; ord < 4; ++ord) {
                    const int tgt = tgts[ord];
                    const int oth = oths[ord];
                    const int ax = axes[ord];
                    const int oax = 1 - ax;

                    const int64_t min_o = iv_gap(boxes[tgt][oax][0], boxes[tgt][oax][1],
                                                 boxes[oth][oax][0], boxes[oth][oax][1]);
                    const UInt128 min_o2 = mul64(static_cast<uint64_t>(min_o), static_cast<uint64_t>(min_o));
                    if (cmp128(min_o2, U2_u128) > 0) {
                        *out_num_steps = nsteps;
                        *out_term_rule = G1_TERM_GAP_GT_U2;
                        *out_term_i = static_cast<uint8_t>(tgt);
                        *out_term_j = static_cast<uint8_t>(oth);
                        return true;
                    }
                    const UInt128 rem_hi = sub128(U2_u128, min_o2);
                    const UInt128 up_u128 = ceilsqrt128(rem_hi);
                    if (up_u128.hi != 0ULL || up_u128.lo > 0xFFFFFFFFULL) {
                        *out_num_steps = nsteps;
                        *out_term_rule = G1_TERM_INVALID_OVERFLOW;
                        *out_term_i = static_cast<uint8_t>(tgt);
                        *out_term_j = static_cast<uint8_t>(oth);
                        return true;
                    }
                    const int64_t up = static_cast<int64_t>(up_u128.lo);
                    const int64_t a0 = boxes[tgt][ax][0];
                    const int64_t b0 = boxes[tgt][ax][1];
                    const int64_t c0 = boxes[oth][ax][0];
                    const int64_t d0 = boxes[oth][ax][1];
                    const int64_t u1 = (a0 >= c0 - up) ? a0 : (c0 - up);
                    const int64_t v1 = (b0 <= d0 + up) ? b0 : (d0 + up);
                    if (u1 != a0 || v1 != b0) {
                        if (nsteps >= max_steps) {
                            *out_num_steps = nsteps;
                            *out_term_rule = G1_TERM_INVALID_OVERFLOW;
                            *out_term_i = static_cast<uint8_t>(tgt);
                            *out_term_j = static_cast<uint8_t>(oth);
                            return true;
                        }
                        step_buf[nsteps++] = G1Step{
                            static_cast<uint32_t>(up),
                            G1_RULE_NARROW_UPPER,
                            static_cast<uint8_t>(tgt),
                            static_cast<uint8_t>(oth),
                            static_cast<uint8_t>(ax),
                        };
                        boxes[tgt][ax][0] = u1;
                        boxes[tgt][ax][1] = v1;
                        changed = true;
                        if (u1 > v1) {
                            *out_num_steps = nsteps;
                            *out_term_rule = G1_TERM_EMPTY_INTERVAL;
                            *out_term_i = static_cast<uint8_t>(tgt);
                            *out_term_j = static_cast<uint8_t>(oth);
                            return true;
                        }
                    }

                    const int64_t max_o = iv_reach(boxes[tgt][oax][0], boxes[tgt][oax][1],
                                                   boxes[oth][oax][0], boxes[oth][oax][1]);
                    if (max_o < 0) {
                        *out_num_steps = nsteps;
                        *out_term_rule = G1_TERM_INVALID_OVERFLOW;
                        *out_term_i = static_cast<uint8_t>(tgt);
                        *out_term_j = static_cast<uint8_t>(oth);
                        return true;
                    }
                    const UInt128 max_o2 = mul64(static_cast<uint64_t>(max_o), static_cast<uint64_t>(max_o));
                    if (cmp128(max_o2, L_u128) < 0) {
                        const UInt128 z = sub128(L_u128, max_o2);
                        const uint64_t lo_u64 = isqrt128(z);
                        if (lo_u64 > 0xFFFFFFFFULL) {
                            *out_num_steps = nsteps;
                            *out_term_rule = G1_TERM_INVALID_OVERFLOW;
                            *out_term_i = static_cast<uint8_t>(tgt);
                            *out_term_j = static_cast<uint8_t>(oth);
                            return true;
                        }
                        const int64_t lo_k = static_cast<int64_t>(lo_u64);
                        const int64_t a2 = boxes[tgt][ax][0];
                        const int64_t b2 = boxes[tgt][ax][1];
                        int64_t u2 = a2;
                        int64_t v2 = b2;
                        if (b2 - c0 < lo_k && d0 - lo_k < v2) {
                            v2 = d0 - lo_k;
                        }
                        if (d0 - a2 < lo_k && c0 + lo_k > u2) {
                            u2 = c0 + lo_k;
                        }
                        if (u2 != a2 || v2 != b2) {
                            if (nsteps >= max_steps) {
                                *out_num_steps = nsteps;
                                *out_term_rule = G1_TERM_INVALID_OVERFLOW;
                                *out_term_i = static_cast<uint8_t>(tgt);
                                *out_term_j = static_cast<uint8_t>(oth);
                                return true;
                            }
                            step_buf[nsteps++] = G1Step{
                                static_cast<uint32_t>(lo_k),
                                G1_RULE_NARROW_LOWER,
                                static_cast<uint8_t>(tgt),
                                static_cast<uint8_t>(oth),
                                static_cast<uint8_t>(ax),
                            };
                            boxes[tgt][ax][0] = u2;
                            boxes[tgt][ax][1] = v2;
                            changed = true;
                            if (u2 > v2) {
                                *out_num_steps = nsteps;
                                *out_term_rule = G1_TERM_EMPTY_INTERVAL;
                                *out_term_i = static_cast<uint8_t>(tgt);
                                *out_term_j = static_cast<uint8_t>(oth);
                                return true;
                            }
                        }
                    }
                }
            }
        }
        if (!changed) {
            break;
        }
    }

    *out_num_steps = 0;
    *out_term_rule = G1_TERM_SURVIVED;
    *out_term_i = 0;
    *out_term_j = 0;
    return false;
}

}  // namespace g1
}  // namespace erdos103
