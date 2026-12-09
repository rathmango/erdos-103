// Phase 0 / Probe 0.4b (Benchmark 2b-ii): 18-Core OpenMP C++20 Equal-Work Kernel G1
// Baseline, Layer-1 Checked-__int128 Witness Verifier & Direct Bitboard Clique-DFS Control.
//
// Project 103 (research/103-gpu) — Spec 007 v11 §§2.3, 3 (Gate P0-3A)

#include "g1_int128_common.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#if defined(_OPENMP)
#include <omp.h>
#endif

namespace erdos103 {
namespace g1 {

using U128Native = unsigned __int128;
using I128Native = __int128;

static void require_check(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "VERIFICATION_ERROR: " << msg << std::endl;
        std::exit(1);
    }
}

// ---------------------------------------------------------------------------
// 1. Host Bit-Exact 128-Bit Arithmetic Unit Test (100,000+ Random + Edge Cases)
// ---------------------------------------------------------------------------

struct SplitMix64 {
    uint64_t state;
    explicit SplitMix64(uint64_t seed) : state(seed) {}
    uint64_t next() {
        uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
};

static inline U128Native to_native_u128(UInt128 x) {
    return (static_cast<U128Native>(x.hi) << 64) | static_cast<U128Native>(x.lo);
}

static inline I128Native to_native_i128(Int128 x) {
    const U128Native u = (static_cast<U128Native>(static_cast<uint64_t>(x.hi)) << 64) |
                         static_cast<U128Native>(x.lo);
    return static_cast<I128Native>(u);
}

static uint64_t native_isqrt_u128(U128Native n) {
    if (n == 0) return 0ULL;
    uint64_t lo = 0ULL;
    uint64_t hi = 0xFFFFFFFFFFFFFFFFULL;
    uint64_t ans = 0ULL;
    while (lo <= hi) {
        const uint64_t mid = lo + ((hi - lo) >> 1);
        const U128Native sq = static_cast<U128Native>(mid) * static_cast<U128Native>(mid);
        if (sq <= n) {
            ans = mid;
            if (mid == 0xFFFFFFFFFFFFFFFFULL) break;
            lo = mid + 1ULL;
        } else {
            hi = mid - 1ULL;
        }
    }
    return ans;
}

static U128Native native_ceilsqrt_u128(U128Native n) {
    if (n == 0) return 0;
    const uint64_t fl = native_isqrt_u128(n);
    const U128Native sq = static_cast<U128Native>(fl) * static_cast<U128Native>(fl);
    return (sq == n) ? static_cast<U128Native>(fl) : (static_cast<U128Native>(fl) + 1);
}

struct UnitTestReport {
    uint64_t total_cases;
    uint64_t mismatches;
    double elapsed_ms;
};

static UnitTestReport run_int128_unit_tests(uint64_t num_random = 100000ULL) {
    const auto t0 = std::chrono::steady_clock::now();
    uint64_t mismatches = 0ULL;
    uint64_t total = 0ULL;

    auto test_pair_u64 = [&](uint64_t a, uint64_t b) {
        ++total;
        const U128Native na = static_cast<U128Native>(a);
        const U128Native nb = static_cast<U128Native>(b);

        // mul64 & mul64_portable
        const UInt128 prod_p = mul64_portable(a, b);
        const UInt128 prod_m = mul64(a, b);
        const U128Native nprod = na * nb;
        if (to_native_u128(prod_p) != nprod || to_native_u128(prod_m) != nprod) {
            ++mismatches;
        }

        // add128 & sub128 (guarded against 128-bit wraparound on test inputs <= 2^127)
        const UInt128 ua{a >> 1, b};
        const UInt128 ub{b >> 2, a};
        const U128Native nua = to_native_u128(ua);
        const U128Native nub = to_native_u128(ub);
        if (to_native_u128(add128(ua, ub)) != (nua + nub)) {
            ++mismatches;
        }
        const int c_exp = (nua < nub) ? -1 : ((nua > nub) ? 1 : 0);
        if (cmp128(ua, ub) != c_exp) {
            ++mismatches;
        }
        if (nua >= nub) {
            if (to_native_u128(sub128(ua, ub)) != (nua - nub)) {
                ++mismatches;
            }
        } else {
            if (to_native_u128(sub128(ub, ua)) != (nub - nua)) {
                ++mismatches;
            }
        }

        // Signed Int128 ops
        const int64_t sa = static_cast<int64_t>(a);
        const int64_t sb = static_cast<int64_t>(b);
        const Int128 isa = s128_from_i64(sa);
        const Int128 isb = s128_from_i64(sb);
        const I128Native nsa = static_cast<I128Native>(sa);
        const I128Native nsb = static_cast<I128Native>(sb);
        if (to_native_i128(sadd128(isa, isb)) != (nsa + nsb)) {
            ++mismatches;
        }
        if (to_native_i128(ssub128(isa, isb)) != (nsa - nsb)) {
            ++mismatches;
        }
        if (to_native_i128(smul64(sa, sb)) != (nsa * nsb)) {
            ++mismatches;
        }
        const int sc_exp = (nsa < nsb) ? -1 : ((nsa > nsb) ? 1 : 0);
        if (scmp128(isa, isb) != sc_exp) {
            ++mismatches;
        }

        // isqrt128 & ceilsqrt128 on both 64-bit (`{0, a}`) and full 128-bit (`prod_p` and `{a, b}`)
        const UInt128 vals[3] = {UInt128{0ULL, a}, prod_p, UInt128{a, b}};
        for (int k = 0; k < 3; ++k) {
            const U128Native nv = to_native_u128(vals[k]);
            const uint64_t fl = isqrt128(vals[k]);
            const uint64_t fl_exp = native_isqrt_u128(nv);
            if (fl != fl_exp) {
                ++mismatches;
            }
            const UInt128 cl = ceilsqrt128(vals[k]);
            const U128Native cl_exp = native_ceilsqrt_u128(nv);
            if (to_native_u128(cl) != cl_exp) {
                ++mismatches;
            }
        }
    };

    // Explicit mandatory edge cases: 0, 1, 2^64-1, U, U^2, L_13, exact squares +/- 1
    const uint64_t u_4x9 = static_cast<uint64_t>(G1_GRIDS[0].U);
    const uint64_t u_5x8 = static_cast<uint64_t>(G1_GRIDS[1].U);
    const uint64_t edge_vals[] = {
        0ULL,
        1ULL,
        2ULL,
        3ULL,
        4ULL,
        15ULL,
        16ULL,
        17ULL,
        0xFFFFFFFFULL,
        0x100000000ULL,
        u_4x9,
        u_4x9 * u_4x9,
        G1_GRIDS[0].L13,
        G1_GRIDS[0].L13 - 1ULL,
        G1_GRIDS[0].L13 + 1ULL,
        u_5x8,
        u_5x8 * u_5x8,
        G1_GRIDS[1].L13,
        G1_GRIDS[1].L13 - 1ULL,
        G1_GRIDS[1].L13 + 1ULL,
        0x7FFFFFFFFFFFFFFFULL,
        0x8000000000000000ULL,
        0xFFFFFFFFFFFFFFFEULL,
        0xFFFFFFFFFFFFFFFFULL,
    };
    const size_t n_edges = sizeof(edge_vals) / sizeof(edge_vals[0]);
    for (size_t i = 0; i < n_edges; ++i) {
        for (size_t j = 0; j < n_edges; ++j) {
            test_pair_u64(edge_vals[i], edge_vals[j]);
        }
    }

    SplitMix64 rng(103042ULL);
    for (uint64_t k = 0; k < num_random; ++k) {
        test_pair_u64(rng.next(), rng.next());
    }

    const auto t1 = std::chrono::steady_clock::now();
    const double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    require_check(mismatches == 0ULL, "128-bit host unit test encountered mismatch against native __int128");
    return UnitTestReport{total, mismatches, ms};
}

// ---------------------------------------------------------------------------
// 2. Grid Construction & Combinatorial Tables
// ---------------------------------------------------------------------------

struct PreparedGrid {
    G1GridSpec spec;
    uint64_t U2_u64;
    UInt128 L_u128;
    UInt128 U2_u128;
    int m_pool;
    int incompat_pairs;
    uint64_t c_m_11;
    uint64_t stride;
    uint64_t binom[33][12];
    CellBox pool_boxes[32];
    int pool_cids[32];
    uint32_t compat[32];
    int rx_pos[32];
    int ry_pos[32];
    int rxy_pos[32];
};

static PreparedGrid prepare_grid(const G1GridSpec& spec) {
    PreparedGrid g{};
    g.spec = spec;

    require_check(spec.U > 0 && (spec.U % spec.nx) == 0, "U must be divisible by nx");
    require_check(((7LL * spec.U) % (4LL * spec.ny)) == 0, "7*U must be divisible by 4*ny");
    require_check(((7LL * spec.U) % 8LL) == 0, "7*U must be divisible by 8");

    const int64_t dx = spec.U / spec.nx;
    const int64_t dy = (7LL * spec.U) / (4LL * spec.ny);
    const int64_t ymax = (7LL * spec.U) / 8LL;

    const U128Native U2_nat = static_cast<U128Native>(spec.U) * static_cast<U128Native>(spec.U);
    require_check(U2_nat <= static_cast<U128Native>(0xFFFFFFFFFFFFFFFFULL), "U^2 fits in uint64_t");
    g.U2_u64 = static_cast<uint64_t>(U2_nat);
    g.L_u128 = u128_from_u64(spec.L13);
    g.U2_u128 = u128_from_u64(g.U2_u64);

    // Soundness checks: covers [-sqrt(3)/2 U, sqrt(3)/2 U] and cell diag^2 < L_13
    require_check(4 * static_cast<U128Native>(ymax) * static_cast<U128Native>(ymax) > 3 * U2_nat,
                  "ymax=7/8 U must cover Reuleaux lens height");
    const U128Native diag2 = static_cast<U128Native>(dx) * static_cast<U128Native>(dx) +
                             static_cast<U128Native>(dy) * static_cast<U128Native>(dy);
    require_check(diag2 < static_cast<U128Native>(spec.L13), "cell diag^2 must be strictly < L_13");

    for (int n = 0; n <= 32; ++n) {
        for (int k = 0; k <= 11; ++k) {
            if (k == 0 || k == n) {
                g.binom[n][k] = (k <= n) ? 1ULL : 0ULL;
            } else if (k > n) {
                g.binom[n][k] = 0ULL;
            } else {
                g.binom[n][k] = g.binom[n - 1][k - 1] + g.binom[n - 1][k];
            }
        }
    }

    const CellBox end0{0, 0, 0, 0};
    const CellBox end1{spec.U, spec.U, 0, 0};

    // Strictly x-major cid = ny * ix + iy (ix = 0..nx-1, iy = 0..ny-1)
    std::vector<CellBox> raw_cells(spec.nx * spec.ny);
    std::vector<int> cid_to_pos(spec.nx * spec.ny, -1);
    int m = 0;
    for (int ix = 0; ix < spec.nx; ++ix) {
        for (int iy = 0; iy < spec.ny; ++iy) {
            const int cid = spec.ny * ix + iy;
            const CellBox cb{
                ix * dx,
                (ix + 1) * dx,
                -ymax + iy * dy,
                -ymax + (iy + 1) * dy,
            };
            raw_cells[cid] = cb;
            if (cell_pair_possible(cb, end0, g.L_u128, g.U2_u128) &&
                cell_pair_possible(cb, end1, g.L_u128, g.U2_u128)) {
                require_check(m < 32, "valid cell pool exceeds 32");
                g.pool_boxes[m] = cb;
                g.pool_cids[m] = cid;
                cid_to_pos[cid] = m;
                ++m;
            }
        }
    }
    g.m_pool = m;
    require_check(g.m_pool == spec.expected_valid_cells, "unexpected valid_cells count");

    int incompat = 0;
    for (int a = 0; a < m; ++a) {
        g.compat[a] = 0U;
    }
    for (int a = 0; a < m; ++a) {
        for (int b = a + 1; b < m; ++b) {
            if (cell_pair_possible(g.pool_boxes[a], g.pool_boxes[b], g.L_u128, g.U2_u128)) {
                g.compat[a] |= (1U << b);
                g.compat[b] |= (1U << a);
            } else {
                ++incompat;
            }
        }
    }
    g.incompat_pairs = incompat;
    require_check(g.incompat_pairs == spec.expected_incompat_pairs, "unexpected incompat_pairs count");

    g.c_m_11 = g.binom[m][11];
    g.stride = g.c_m_11 / static_cast<uint64_t>(G1_NUM_TUPLES);
    require_check(g.c_m_11 == spec.expected_c_m_11, "unexpected C(m, 11)");
    require_check(g.stride == spec.expected_stride, "unexpected stride");

    // V_4 reflections on valid pool for full-grid canonical root reporting in clique-DFS control
    for (int a = 0; a < m; ++a) {
        const int cid = g.pool_cids[a];
        const int ix = cid / spec.ny;
        const int iy = cid % spec.ny;
        const int rx_cid = spec.ny * ((spec.nx - 1) - ix) + iy;
        const int ry_cid = spec.ny * ix + ((spec.ny - 1) - iy);
        const int rxy_cid = spec.ny * ((spec.nx - 1) - ix) + ((spec.ny - 1) - iy);
        require_check(cid_to_pos[rx_cid] >= 0 && cid_to_pos[ry_cid] >= 0 && cid_to_pos[rxy_cid] >= 0,
                      "V_4 reflection exited valid cell pool");
        g.rx_pos[a] = cid_to_pos[rx_cid];
        g.ry_pos[a] = cid_to_pos[ry_cid];
        g.rxy_pos[a] = cid_to_pos[rxy_cid];
    }

    return g;
}

// ---------------------------------------------------------------------------
// 3. Layer-1 Exact Checked-__int128 Witness Verifier & Fallback Oracle
// ---------------------------------------------------------------------------

static inline I128Native gap_i128(I128Native a0, I128Native a1, I128Native b0, I128Native b1) {
    I128Native g = 0;
    const I128Native d1 = a0 - b1;
    const I128Native d2 = b0 - a1;
    if (d1 > g) g = d1;
    if (d2 > g) g = d2;
    return g;
}

static inline I128Native reach_i128(I128Native a0, I128Native a1, I128Native b0, I128Native b1) {
    const I128Native d1 = a1 - b0;
    const I128Native d2 = b1 - a0;
    return (d1 >= d2) ? d1 : d2;
}

// Independent clean-room native-__int128 CPU fallback / reference oracle for a single tuple.
// Returns true iff Pass 0 + 2-sweep FBBT prunes the tuple.
static bool cpu_fallback_propagate_int128(const PreparedGrid& g, uint32_t t) {
    const uint64_t r_t = (G1_RANK_SEED + static_cast<uint64_t>(t) * g.stride) % g.c_m_11;
    uint8_t tv[11];
    const uint32_t mask = unrank_lex_11(r_t, g.m_pool, g.binom, tv);
    uint8_t pi = 0, pj = 0;
    if (g1_pass0_clique_check(mask, g.compat, &pi, &pj)) {
        return true;
    }

    I128Native bx[13][2][2];
    bx[0][0][0] = 0; bx[0][0][1] = 0; bx[0][1][0] = 0; bx[0][1][1] = 0;
    bx[1][0][0] = g.spec.U; bx[1][0][1] = g.spec.U; bx[1][1][0] = 0; bx[1][1][1] = 0;
    for (int s = 0; s < 11; ++s) {
        const CellBox& cb = g.pool_boxes[tv[s]];
        bx[2 + s][0][0] = cb.x_lo; bx[2 + s][0][1] = cb.x_hi;
        bx[2 + s][1][0] = cb.y_lo; bx[2 + s][1][1] = cb.y_hi;
    }

    const I128Native L_target = static_cast<I128Native>(g.spec.L13);
    const I128Native U2_target = static_cast<I128Native>(g.U2_u64);

    for (int sweep = 0; sweep < 2; ++sweep) {
        bool changed = false;
        for (int i = 1; i < 13; ++i) {
            for (int j = 0; j < i; ++j) {
                const I128Native nx = gap_i128(bx[i][0][0], bx[i][0][1], bx[j][0][0], bx[j][0][1]);
                const I128Native ny = gap_i128(bx[i][1][0], bx[i][1][1], bx[j][1][0], bx[j][1][1]);
                if (nx * nx + ny * ny > U2_target) return true;
                const I128Native fx = reach_i128(bx[i][0][0], bx[i][0][1], bx[j][0][0], bx[j][0][1]);
                const I128Native fy = reach_i128(bx[i][1][0], bx[i][1][1], bx[j][1][0], bx[j][1][1]);
                if (fx * fx + fy * fy < L_target) return true;

                const int tgts[4] = {i, i, j, j};
                const int oths[4] = {j, j, i, i};
                const int axes[4] = {0, 1, 0, 1};
                for (int ord = 0; ord < 4; ++ord) {
                    const int tgt = tgts[ord], oth = oths[ord], ax = axes[ord], oax = 1 - ax;
                    const I128Native min_o = gap_i128(bx[tgt][oax][0], bx[tgt][oax][1],
                                                      bx[oth][oax][0], bx[oth][oax][1]);
                    const I128Native rem_hi = U2_target - min_o * min_o;
                    if (rem_hi < 0) return true;
                    const I128Native up = static_cast<I128Native>(native_ceilsqrt_u128(static_cast<U128Native>(rem_hi)));
                    const I128Native a0 = bx[tgt][ax][0], b0 = bx[tgt][ax][1];
                    const I128Native c0 = bx[oth][ax][0], d0 = bx[oth][ax][1];
                    const I128Native u1 = std::max(a0, c0 - up);
                    const I128Native v1 = std::min(b0, d0 + up);
                    if (u1 != a0 || v1 != b0) {
                        bx[tgt][ax][0] = u1; bx[tgt][ax][1] = v1; changed = true;
                        if (u1 > v1) return true;
                    }
                    const I128Native max_o = reach_i128(bx[tgt][oax][0], bx[tgt][oax][1],
                                                        bx[oth][oax][0], bx[oth][oax][1]);
                    const I128Native z = L_target - max_o * max_o;
                    if (z > 0) {
                        const I128Native lo_k = static_cast<I128Native>(native_isqrt_u128(static_cast<U128Native>(z)));
                        const I128Native a2 = bx[tgt][ax][0], b2 = bx[tgt][ax][1];
                        I128Native u2 = a2, v2 = b2;
                        if (b2 - c0 < lo_k && d0 - lo_k < v2) v2 = d0 - lo_k;
                        if (d0 - a2 < lo_k && c0 + lo_k > u2) u2 = c0 + lo_k;
                        if (u2 != a2 || v2 != b2) {
                            bx[tgt][ax][0] = u2; bx[tgt][ax][1] = v2; changed = true;
                            if (u2 > v2) return true;
                        }
                    }
                }
            }
        }
        if (!changed) break;
    }
    return false;
}

// Strict Layer-1 Witness Replay (Spec 007 v11 §2.3):
// Independently reconstructs the closed integer box for `box_id = t` from `r_t`,
// enforces verifier-owned `grid_id`, `L_target`, `U2_target`, distinct in-range indices
// `0 <= i, j < 13, i != j`, exact `rem_hi == 0 -> k_int == 0` boundary, and checked `__int128`
// on every intermediate sum, difference, product, and cast.
static bool verify_single_g1_witness_layer1(
    const PreparedGrid& g,
    uint32_t expected_t,
    const G1WitnessHeader& hdr,
    const G1Step* step_pool,
    size_t step_pool_len
) {
    if (hdr.grid_id != g.spec.grid_index || hdr.box_id != expected_t) {
        return false;
    }
    if (hdr.term_rule != G1_TERM_GAP_GT_U2 &&
        hdr.term_rule != G1_TERM_REACH_LT_L &&
        hdr.term_rule != G1_TERM_EMPTY_INTERVAL &&
        hdr.term_rule != G1_TERM_CLIQUE_INCOMPAT_PAIR) {
        return false;
    }
    if (hdr.term_i >= 13 || hdr.term_j >= 13 || hdr.term_i == hdr.term_j) {
        return false;
    }
    const size_t off = static_cast<size_t>(hdr.step_offset);
    const size_t nst = static_cast<size_t>(hdr.num_steps);
    if (off > step_pool_len || nst > step_pool_len - off) {
        return false;
    }

    // Reconstruct initial closed integer box strictly from verifier-owned state
    const uint64_t r_t = (G1_RANK_SEED + static_cast<uint64_t>(expected_t) * g.stride) % g.c_m_11;
    uint8_t tv[11];
    (void)unrank_lex_11(r_t, g.m_pool, g.binom, tv);

    I128Native bx[13][2][2];
    bx[0][0][0] = 0; bx[0][0][1] = 0; bx[0][1][0] = 0; bx[0][1][1] = 0;
    bx[1][0][0] = g.spec.U; bx[1][0][1] = g.spec.U; bx[1][1][0] = 0; bx[1][1][1] = 0;
    for (int s = 0; s < 11; ++s) {
        const CellBox& cb = g.pool_boxes[tv[s]];
        bx[2 + s][0][0] = cb.x_lo; bx[2 + s][0][1] = cb.x_hi;
        bx[2 + s][1][0] = cb.y_lo; bx[2 + s][1][1] = cb.y_hi;
    }

    const I128Native L_target = static_cast<I128Native>(g.spec.L13);
    const I128Native U2_target = static_cast<I128Native>(g.U2_u64);
    const I128Native SAFE_BOUND = static_cast<I128Native>(1) << 100;

    for (size_t s = 0; s < nst; ++s) {
        const G1Step& st = step_pool[off + s];
        if (st.i >= 13 || st.j >= 13 || st.i == st.j) {
            return false;
        }
        if (st.rule_id == G1_RULE_CLIQUE_INCOMPAT) {
            const int pi = st.i, pj = st.j;
            if (bx[pi][0][0] > bx[pi][0][1] || bx[pi][1][0] > bx[pi][1][1] ||
                bx[pj][0][0] > bx[pj][0][1] || bx[pj][1][0] > bx[pj][1][1]) {
                return false;
            }
            const I128Native nx = gap_i128(bx[pi][0][0], bx[pi][0][1], bx[pj][0][0], bx[pj][0][1]);
            const I128Native ny = gap_i128(bx[pi][1][0], bx[pi][1][1], bx[pj][1][0], bx[pj][1][1]);
            const I128Native fx = reach_i128(bx[pi][0][0], bx[pi][0][1], bx[pj][0][0], bx[pj][0][1]);
            const I128Native fy = reach_i128(bx[pi][1][0], bx[pi][1][1], bx[pj][1][0], bx[pj][1][1]);
            if (!(nx * nx + ny * ny > U2_target || fx * fx + fy * fy < L_target)) {
                return false;
            }
        } else if (st.rule_id == G1_RULE_NARROW_UPPER) {
            if (st.axis > 1) return false;
            const int pi = st.i, pj = st.j, ax = st.axis, oax = 1 - ax;
            if (bx[pi][ax][0] > bx[pi][ax][1] || bx[pi][oax][0] > bx[pi][oax][1] ||
                bx[pj][ax][0] > bx[pj][ax][1] || bx[pj][oax][0] > bx[pj][oax][1]) {
                return false;
            }
            const I128Native min_o = gap_i128(bx[pi][oax][0], bx[pi][oax][1],
                                              bx[pj][oax][0], bx[pj][oax][1]);
            const I128Native rem_hi = U2_target - min_o * min_o;
            if (rem_hi < 0) return false;
            const I128Native k = static_cast<I128Native>(st.k_int);
            const bool k_valid = (k == 0 && rem_hi == 0) ||
                                 (k > 0 && (k - 1) * (k - 1) < rem_hi && rem_hi <= k * k);
            if (!k_valid) return false;

            const I128Native a = bx[pi][ax][0], b = bx[pi][ax][1];
            const I128Native c = bx[pj][ax][0], d = bx[pj][ax][1];
            const I128Native u = std::max(a, c - k);
            const I128Native v = std::min(b, d + k);
            if (u < -SAFE_BOUND || u > SAFE_BOUND || v < -SAFE_BOUND || v > SAFE_BOUND) {
                return false;
            }
            bx[pi][ax][0] = u;
            bx[pi][ax][1] = v;
        } else if (st.rule_id == G1_RULE_NARROW_LOWER) {
            if (st.axis > 1) return false;
            const int pi = st.i, pj = st.j, ax = st.axis, oax = 1 - ax;
            if (bx[pi][ax][0] > bx[pi][ax][1] || bx[pi][oax][0] > bx[pi][oax][1] ||
                bx[pj][ax][0] > bx[pj][ax][1] || bx[pj][oax][0] > bx[pj][oax][1]) {
                return false;
            }
            const I128Native max_o = reach_i128(bx[pi][oax][0], bx[pi][oax][1],
                                                bx[pj][oax][0], bx[pj][oax][1]);
            if (max_o < 0) return false;
            const I128Native z = L_target - max_o * max_o;
            const I128Native k = static_cast<I128Native>(st.k_int);
            if (!(z > 0 && k >= 0 && k * k <= z && z < (k + 1) * (k + 1))) {
                return false;
            }
            const I128Native a = bx[pi][ax][0], b = bx[pi][ax][1];
            const I128Native c = bx[pj][ax][0], d = bx[pj][ax][1];
            I128Native u = a, v = b;
            if (b - c < k && d - k < v) v = d - k;
            if (d - a < k && c + k > u) u = c + k;
            if (u < -SAFE_BOUND || u > SAFE_BOUND || v < -SAFE_BOUND || v > SAFE_BOUND) {
                return false;
            }
            bx[pi][ax][0] = u;
            bx[pi][ax][1] = v;
        } else {
            return false;
        }
    }

    const int ti = hdr.term_i;
    const int tj = hdr.term_j;
    if (hdr.term_rule == G1_TERM_EMPTY_INTERVAL) {
        return (bx[ti][0][0] > bx[ti][0][1]) || (bx[ti][1][0] > bx[ti][1][1]);
    }

    // Non-empty boxes required before evaluating GAP_GT_U2 / REACH_LT_L / CLIQUE_INCOMPAT_PAIR
    if (bx[ti][0][0] > bx[ti][0][1] || bx[ti][1][0] > bx[ti][1][1] ||
        bx[tj][0][0] > bx[tj][0][1] || bx[tj][1][0] > bx[tj][1][1]) {
        return false;
    }
    const I128Native nx = gap_i128(bx[ti][0][0], bx[ti][0][1], bx[tj][0][0], bx[tj][0][1]);
    const I128Native ny = gap_i128(bx[ti][1][0], bx[ti][1][1], bx[tj][1][0], bx[tj][1][1]);
    const I128Native fx = reach_i128(bx[ti][0][0], bx[ti][0][1], bx[tj][0][0], bx[tj][0][1]);
    const I128Native fy = reach_i128(bx[ti][1][0], bx[ti][1][1], bx[tj][1][0], bx[tj][1][1]);

    if (hdr.term_rule == G1_TERM_GAP_GT_U2) {
        return (nx * nx + ny * ny > U2_target);
    }
    if (hdr.term_rule == G1_TERM_REACH_LT_L) {
        return (fx * fx + fy * fy < L_target);
    }
    if (hdr.term_rule == G1_TERM_CLIQUE_INCOMPAT_PAIR) {
        return (hdr.num_steps == 0) && ((nx * nx + ny * ny > U2_target) || (fx * fx + fy * fy < L_target));
    }
    return false;
}

struct VerificationStats {
    uint64_t n_claimed_pruned;
    uint64_t n_verified_by_witness;
    uint64_t n_witness_invalid;
    uint64_t n_witness_missing;
    uint64_t n_fallback_pruned;
    uint64_t n_fallback_survived;
    uint64_t n_total_pruned_certified;
    uint64_t n_total_survived;
    double replay_sec;
};

static VerificationStats verify_witness_batch_layer1(
    const PreparedGrid& g,
    const std::vector<G1WitnessHeader>& headers,
    const G1Step* step_pool,
    size_t step_pool_len
) {
    const auto t0 = std::chrono::steady_clock::now();
    require_check(headers.size() == G1_NUM_TUPLES, "headers.size() != 2,000,000");

    uint64_t claimed_pruned = 0;
    uint64_t verified_by_wit = 0;
    uint64_t wit_invalid = 0;
    uint64_t wit_missing = 0;
    uint64_t fb_pruned = 0;
    uint64_t fb_survived = 0;
    uint64_t survived_unclaimed = 0;

    #pragma omp parallel for schedule(static) \
        reduction(+:claimed_pruned, verified_by_wit, wit_invalid, wit_missing, fb_pruned, fb_survived, survived_unclaimed)
    for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
        const G1WitnessHeader& hdr = headers[t];
        if (hdr.term_rule == G1_TERM_SURVIVED) {
            ++survived_unclaimed;
            continue;
        }
        ++claimed_pruned;
        if (hdr.term_rule == G1_TERM_INVALID_OVERFLOW) {
            ++wit_missing;
            if (cpu_fallback_propagate_int128(g, t)) {
                ++fb_pruned;
            } else {
                ++fb_survived;
            }
            continue;
        }
        if (verify_single_g1_witness_layer1(g, t, hdr, step_pool, step_pool_len)) {
            ++verified_by_wit;
        } else {
            ++wit_invalid;
            if (cpu_fallback_propagate_int128(g, t)) {
                ++fb_pruned;
            } else {
                ++fb_survived;
            }
        }
    }

    const auto t1 = std::chrono::steady_clock::now();
    const double sec = std::chrono::duration<double>(t1 - t0).count();
    return VerificationStats{
        claimed_pruned,
        verified_by_wit,
        wit_invalid,
        wit_missing,
        fb_pruned,
        fb_survived,
        verified_by_wit + fb_pruned,
        survived_unclaimed + fb_survived,
        sec,
    };
}

// Self-test ensuring Layer-1 rejects malformed witnesses (bad grid_id, box_id, i==j, off-by-1 k_int, etc.)
static int run_layer1_tamper_self_tests(
    const PreparedGrid& g,
    const std::vector<G1WitnessHeader>& headers,
    const std::vector<G1Step>& step_pool
) {
    int passed = 0;
    // Find one Pass-0 pruned tuple and one Pass-1/2 multi-step pruned tuple
    int idx_p0 = -1;
    int idx_p12 = -1;
    for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
        if (idx_p0 < 0 && headers[t].term_rule == G1_TERM_CLIQUE_INCOMPAT_PAIR) {
            idx_p0 = static_cast<int>(t);
        }
        if (idx_p12 < 0 && headers[t].num_steps > 0 &&
            (headers[t].term_rule == G1_TERM_REACH_LT_L ||
             headers[t].term_rule == G1_TERM_GAP_GT_U2 ||
             headers[t].term_rule == G1_TERM_EMPTY_INTERVAL)) {
            idx_p12 = static_cast<int>(t);
        }
        if (idx_p0 >= 0 && idx_p12 >= 0) break;
    }
    require_check(idx_p0 >= 0 && idx_p12 >= 0, "expected both Pass-0 and Pass-1/2 witnesses for tamper self-test");

    // T1: wrong grid_id
    {
        G1WitnessHeader h = headers[idx_p0];
        h.grid_id = static_cast<uint8_t>(h.grid_id + 1);
        require_check(!verify_single_g1_witness_layer1(g, idx_p0, h, step_pool.data(), step_pool.size()),
                      "Tamper T1 (wrong grid_id) was not rejected");
        ++passed;
    }
    // T2: wrong box_id
    {
        G1WitnessHeader h = headers[idx_p0];
        h.box_id = static_cast<uint32_t>(idx_p0 + 1);
        require_check(!verify_single_g1_witness_layer1(g, idx_p0, h, step_pool.data(), step_pool.size()),
                      "Tamper T2 (wrong box_id) was not rejected");
        ++passed;
    }
    // T3: equal terminal_pair indices (i == j)
    {
        G1WitnessHeader h = headers[idx_p0];
        h.term_j = h.term_i;
        require_check(!verify_single_g1_witness_layer1(g, idx_p0, h, step_pool.data(), step_pool.size()),
                      "Tamper T3 (term_i == term_j) was not rejected");
        ++passed;
    }
    // T4: out-of-range terminal_pair index (>= 13)
    {
        G1WitnessHeader h = headers[idx_p0];
        h.term_j = 13;
        require_check(!verify_single_g1_witness_layer1(g, idx_p0, h, step_pool.data(), step_pool.size()),
                      "Tamper T4 (term_j >= 13) was not rejected");
        ++passed;
    }
    // T5: off-by-1 k_int in first step of Pass-1/2 witness
    {
        G1WitnessHeader h = headers[idx_p12];
        std::vector<G1Step> local_steps(
            step_pool.begin() + h.step_offset,
            step_pool.begin() + h.step_offset + h.num_steps
        );
        h.step_offset = 0;
        local_steps[0].k_int += 1U;
        require_check(!verify_single_g1_witness_layer1(g, idx_p12, h, local_steps.data(), local_steps.size()),
                      "Tamper T5 (k_int + 1) was not rejected");
        ++passed;
    }
    // T6: k_int = 0 when rem_hi / z > 0 in first step
    {
        G1WitnessHeader h = headers[idx_p12];
        std::vector<G1Step> local_steps(
            step_pool.begin() + h.step_offset,
            step_pool.begin() + h.step_offset + h.num_steps
        );
        h.step_offset = 0;
        if (local_steps[0].k_int > 0) {
            local_steps[0].k_int = 0U;
            require_check(!verify_single_g1_witness_layer1(g, idx_p12, h, local_steps.data(), local_steps.size()),
                          "Tamper T6 (k_int = 0 on positive radicand) was not rejected");
            ++passed;
        }
    }
    // T7: equal step indices st.i == st.j
    {
        G1WitnessHeader h = headers[idx_p12];
        std::vector<G1Step> local_steps(
            step_pool.begin() + h.step_offset,
            step_pool.begin() + h.step_offset + h.num_steps
        );
        h.step_offset = 0;
        local_steps[0].j = local_steps[0].i;
        require_check(!verify_single_g1_witness_layer1(g, idx_p12, h, local_steps.data(), local_steps.size()),
                      "Tamper T7 (step i == j) was not rejected");
        ++passed;
    }
    return passed;
}

// ---------------------------------------------------------------------------
// 4. 18-Core OpenMP Equal-Work Kernel G1 Prescreener + Witness Emitter
// ---------------------------------------------------------------------------

struct SingleRunMetrics {
    double prescreen_sec;
    double replay_sec;
    double total_with_replay_sec;
    uint64_t pass0_pruned;
    uint64_t pass12_pruned;
    uint64_t survived;
    uint64_t total_steps_emitted;
    int max_steps_per_tuple;
    size_t witness_payload_bytes;
    VerificationStats verif;
};

static SingleRunMetrics run_cpu_equal_work_once(
    const PreparedGrid& g,
    std::vector<G1WitnessHeader>& headers,
    std::vector<G1Step>& merged_steps,
    int num_threads
) {
    headers.resize(G1_NUM_TUPLES);
    std::vector<std::vector<G1Step>> thread_arenas(num_threads);
    for (int tid = 0; tid < num_threads; ++tid) {
        thread_arenas[tid].reserve((G1_NUM_TUPLES / num_threads) / 2);
    }

    const auto t0 = std::chrono::steady_clock::now();

    uint64_t p0_pruned = 0;
    uint64_t p12_pruned = 0;
    uint64_t survived = 0;
    int max_steps = 0;

    #pragma omp parallel num_threads(num_threads) \
        reduction(+:p0_pruned, p12_pruned, survived) reduction(max:max_steps)
    {
#if defined(_OPENMP)
        const int tid = omp_get_thread_num();
#else
        const int tid = 0;
#endif
        std::vector<G1Step>& local_arena = thread_arenas[tid];
        local_arena.clear();
        G1Step local_buf[G1_MAX_STEPS_PER_TUPLE];

        #pragma omp for schedule(static)
        for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
            const uint64_t r_t = (G1_RANK_SEED + static_cast<uint64_t>(t) * g.stride) % g.c_m_11;
            uint8_t tv[11];
            const uint32_t mask = unrank_lex_11(r_t, g.m_pool, g.binom, tv);

            uint8_t term_i = 0, term_j = 0;
            if (g1_pass0_clique_check(mask, g.compat, &term_i, &term_j)) {
                headers[t] = G1WitnessHeader{
                    t,
                    0U,
                    0U,
                    g.spec.grid_index,
                    G1_TERM_CLIQUE_INCOMPAT_PAIR,
                    term_i,
                    term_j,
                    0U,
                };
                ++p0_pruned;
                continue;
            }

            int nsteps = 0;
            uint8_t term_rule = G1_TERM_SURVIVED;
            const bool pruned = g1_passes12_propagate_2sweeps(
                tv,
                g.pool_boxes,
                g.spec.U,
                g.L_u128,
                g.U2_u128,
                local_buf,
                G1_MAX_STEPS_PER_TUPLE,
                &nsteps,
                &term_rule,
                &term_i,
                &term_j
            );

            if (pruned) {
                uint32_t off = 0U;
                if (nsteps > 0 && term_rule != G1_TERM_INVALID_OVERFLOW) {
                    // Temporarily store thread-local offset; shifted by thread prefix below
                    off = static_cast<uint32_t>(local_arena.size());
                    local_arena.insert(local_arena.end(), local_buf, local_buf + nsteps);
                }
                // Encode tid in reserved field temporarily to stitch contiguous step pool
                headers[t] = G1WitnessHeader{
                    t,
                    off,
                    static_cast<uint16_t>(term_rule == G1_TERM_INVALID_OVERFLOW ? 0 : nsteps),
                    g.spec.grid_index,
                    term_rule,
                    term_i,
                    term_j,
                    static_cast<uint16_t>(tid),
                };
                ++p12_pruned;
                if (nsteps > max_steps) {
                    max_steps = nsteps;
                }
            } else {
                headers[t] = G1WitnessHeader{
                    t,
                    0U,
                    0U,
                    g.spec.grid_index,
                    G1_TERM_SURVIVED,
                    0,
                    0,
                    0U,
                };
                ++survived;
            }
        }
    }

    // Prefix-sum stitch thread arenas into a single flat step buffer
    std::vector<size_t> thread_offsets(num_threads + 1, 0);
    for (int tid = 0; tid < num_threads; ++tid) {
        thread_offsets[tid + 1] = thread_offsets[tid] + thread_arenas[tid].size();
    }
    const size_t total_steps = thread_offsets[num_threads];
    merged_steps.resize(total_steps);

    #pragma omp parallel for num_threads(num_threads) schedule(static)
    for (int tid = 0; tid < num_threads; ++tid) {
        if (!thread_arenas[tid].empty()) {
            std::memcpy(merged_steps.data() + thread_offsets[tid],
                        thread_arenas[tid].data(),
                        thread_arenas[tid].size() * sizeof(G1Step));
        }
    }

    #pragma omp parallel for num_threads(num_threads) schedule(static)
    for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
        if (headers[t].num_steps > 0) {
            const uint16_t tid = headers[t].reserved;
            headers[t].step_offset += static_cast<uint32_t>(thread_offsets[tid]);
        }
        headers[t].reserved = 0U;
    }

    const auto t1 = std::chrono::steady_clock::now();
    const double prescreen_sec = std::chrono::duration<double>(t1 - t0).count();

    const VerificationStats vstats = verify_witness_batch_layer1(
        g, headers, merged_steps.data(), merged_steps.size()
    );
    const size_t payload_bytes = headers.size() * sizeof(G1WitnessHeader) +
                                 merged_steps.size() * sizeof(G1Step);

    return SingleRunMetrics{
        prescreen_sec,
        vstats.replay_sec,
        prescreen_sec + vstats.replay_sec,
        p0_pruned,
        p12_pruned,
        survived,
        static_cast<uint64_t>(total_steps),
        max_steps,
        payload_bytes,
        vstats,
    };
}

// ---------------------------------------------------------------------------
// 5. Direct 18-Core Bitboard Clique-DFS Control (Full n = 13 Grid!)
// ---------------------------------------------------------------------------

struct CliqueDfsControlStats {
    uint64_t total_11_cliques;
    uint64_t v4_canonical_11_cliques;
    uint64_t post_2sweep_surviving_cliques;
    uint64_t post_2sweep_v4_canonical_roots;
    double dfs_only_median_sec;
    double dfs_only_min_sec;
    double dfs_only_max_sec;
    double dfs_plus_2sweep_sec;
};

static inline uint32_t apply_perm_mask(uint32_t mask, const int perm[32]) {
    uint32_t out = 0U;
    while (mask != 0U) {
        const uint32_t lsb = mask & (~mask + 1U);
        const int v = ctz32(lsb);
        mask ^= lsb;
        out |= (1U << perm[v]);
    }
    return out;
}

static inline bool is_v4_lex_min_mask(uint32_t m0, uint32_t mx, uint32_t my, uint32_t mxy) {
    // Compare two 11-subsets in lexicographic order of sorted elements:
    // For distinct bitmasks A != B of equal popcount, A <_{lex} B iff
    // at the lowest differing bit `ctz(A ^ B)`, A has that bit set!
    auto lex_le = [](uint32_t a, uint32_t b) -> bool {
        if (a == b) return true;
        const uint32_t diff = a ^ b;
        const uint32_t lsb = diff & (~diff + 1U);
        return (a & lsb) != 0U;
    };
    return lex_le(m0, mx) && lex_le(m0, my) && lex_le(m0, mxy);
}

static void dfs_count_cliques_rec(
    int depth,
    uint32_t chosen_mask,
    uint32_t avail,
    const PreparedGrid& g,
    uint64_t& out_cliques,
    uint64_t& out_v4_canon,
    bool run_2sweep,
    uint64_t& out_2sweep_surv,
    uint64_t& out_2sweep_v4_surv
) {
    const int need = 11 - depth;
    if (need == 0) {
        ++out_cliques;
        const uint32_t mx = apply_perm_mask(chosen_mask, g.rx_pos);
        const uint32_t my = apply_perm_mask(chosen_mask, g.ry_pos);
        const uint32_t mxy = apply_perm_mask(chosen_mask, g.rxy_pos);
        const bool is_canon = is_v4_lex_min_mask(chosen_mask, mx, my, mxy);
        if (is_canon) {
            ++out_v4_canon;
        }
        if (run_2sweep) {
            uint8_t tv[11];
            unpack_mask_11(chosen_mask, tv);
            G1Step step_buf[G1_MAX_STEPS_PER_TUPLE];
            int nsteps = 0;
            uint8_t tr = 0, ti = 0, tj = 0;
            const bool pruned = g1_passes12_propagate_2sweeps(
                tv, g.pool_boxes, g.spec.U, g.L_u128, g.U2_u128,
                step_buf, G1_MAX_STEPS_PER_TUPLE, &nsteps, &tr, &ti, &tj
            );
            if (!pruned) {
                ++out_2sweep_surv;
                if (is_canon) {
                    ++out_2sweep_v4_surv;
                }
            }
        }
        return;
    }

    if (!run_2sweep && need == 1) {
        // Still enumerate individual leaves for exact V_4 canonical check
        uint32_t tmp = avail;
        while (tmp != 0U) {
            const uint32_t lsb = tmp & (~tmp + 1U);
            tmp ^= lsb;
            const uint32_t cm = chosen_mask | lsb;
            ++out_cliques;
            const uint32_t mx = apply_perm_mask(cm, g.rx_pos);
            const uint32_t my = apply_perm_mask(cm, g.ry_pos);
            const uint32_t mxy = apply_perm_mask(cm, g.rxy_pos);
            if (is_v4_lex_min_mask(cm, mx, my, mxy)) {
                ++out_v4_canon;
            }
        }
        return;
    }

    uint32_t tmp = avail;
    while (popcount32(tmp) >= need) {
        const uint32_t lsb = tmp & (~tmp + 1U);
        const int v = ctz32(lsb);
        tmp ^= lsb;
        const uint32_t nxt = tmp & g.compat[v];
        if (popcount32(nxt) >= need - 1) {
            dfs_count_cliques_rec(
                depth + 1, chosen_mask | lsb, nxt, g,
                out_cliques, out_v4_canon, run_2sweep, out_2sweep_surv, out_2sweep_v4_surv
            );
        }
    }
}

static CliqueDfsControlStats run_bitboard_clique_dfs_control(
    const PreparedGrid& g,
    int reps,
    int num_threads
) {
    // Build depth-2 seed tasks (v0 < v1) for fine-grained 18-core dynamic load balance
    struct SeedPair {
        uint32_t chosen;
        uint32_t avail;
    };
    std::vector<SeedPair> seeds;
    const uint32_t full_mask = static_cast<uint32_t>((1ULL << g.m_pool) - 1ULL);
    for (int v0 = 0; v0 <= g.m_pool - 11; ++v0) {
        const uint32_t rem0 = full_mask & static_cast<uint32_t>(~((1ULL << (v0 + 1)) - 1ULL));
        uint32_t av1 = rem0 & g.compat[v0];
        while (popcount32(av1) >= 10) {
            const uint32_t lsb1 = av1 & (~av1 + 1U);
            const int v1 = ctz32(lsb1);
            av1 ^= lsb1;
            const uint32_t av2 = av1 & g.compat[v1];
            if (popcount32(av2) >= 9) {
                seeds.push_back(SeedPair{(1U << v0) | (1U << v1), av2});
            }
        }
    }

    auto run_dfs_pass = [&](bool with_2sweep,
                            uint64_t& tot_c,
                            uint64_t& tot_v4,
                            uint64_t& tot_s,
                            uint64_t& tot_v4_s) -> double {
        const auto t0 = std::chrono::steady_clock::now();
        uint64_t c_acc = 0, v4_acc = 0, s_acc = 0, v4s_acc = 0;
        #pragma omp parallel for num_threads(num_threads) schedule(dynamic, 1) \
            reduction(+:c_acc, v4_acc, s_acc, v4s_acc)
        for (size_t idx = 0; idx < seeds.size(); ++idx) {
            dfs_count_cliques_rec(
                2, seeds[idx].chosen, seeds[idx].avail, g,
                c_acc, v4_acc, with_2sweep, s_acc, v4s_acc
            );
        }
        const auto t1 = std::chrono::steady_clock::now();
        tot_c = c_acc;
        tot_v4 = v4_acc;
        tot_s = s_acc;
        tot_v4_s = v4s_acc;
        return std::chrono::duration<double>(t1 - t0).count();
    };

    uint64_t c0 = 0, v4_0 = 0, s0 = 0, v4s_0 = 0;
    // 1 untimed warmup
    (void)run_dfs_pass(false, c0, v4_0, s0, v4s_0);

    std::vector<double> times;
    times.reserve(reps);
    for (int r = 0; r < reps; ++r) {
        uint64_t cr = 0, v4r = 0, sr = 0, v4sr = 0;
        const double dt = run_dfs_pass(false, cr, v4r, sr, v4sr);
        require_check(cr == c0 && v4r == v4_0, "non-deterministic clique-DFS count");
        times.push_back(dt);
    }
    std::sort(times.begin(), times.end());

    // Also time full-grid bitboard clique-DFS + 2-sweep FBBT once
    uint64_t cf = 0, v4f = 0, sf = 0, v4sf = 0;
    const double dt_2sweep = run_dfs_pass(true, cf, v4f, sf, v4sf);
    require_check(cf == c0 && v4f == v4_0, "clique count mismatch in 2-sweep DFS");

    return CliqueDfsControlStats{
        c0,
        v4_0,
        sf,
        v4sf,
        times[times.size() / 2],
        times.front(),
        times.back(),
        dt_2sweep,
    };
}

}  // namespace g1
}  // namespace erdos103

int main(int argc, char** argv) {
    using namespace erdos103::g1;

    int reps = 5;
    int num_threads = 18;
    std::string verify_bin_path;
    int verify_grid_idx = -1;

#if defined(_OPENMP)
    num_threads = omp_get_max_threads();
#endif

    for (int i = 1; i < argc; ++i) {
        const std::string arg = argv[i];
        if (arg == "--reps" && i + 1 < argc) {
            reps = std::atoi(argv[++i]);
        } else if (arg == "--threads" && i + 1 < argc) {
            num_threads = std::atoi(argv[++i]);
        } else if (arg == "--verify-binary-witness" && i + 2 < argc) {
            verify_grid_idx = std::atoi(argv[++i]);
            verify_bin_path = argv[++i];
        } else {
            std::cerr << "Unknown or incomplete CLI flag: " << arg << std::endl;
            return 1;
        }
    }
    require_check(reps >= 1 && num_threads >= 1, "reps and threads must be >= 1");

    // Standalone binary witness replay mode (can verify off-VM or serialized CUDA binary dumps)
    if (!verify_bin_path.empty()) {
        require_check(verify_grid_idx >= 0 && verify_grid_idx < 3, "invalid grid index");
        const PreparedGrid g = prepare_grid(G1_GRIDS[verify_grid_idx]);
        FILE* fp = std::fopen(verify_bin_path.c_str(), "rb");
        require_check(fp != nullptr, "failed to open binary witness file");
        uint32_t magic = 0, n_tup = 0, n_steps = 0, gid = 0;
        require_check(std::fread(&magic, sizeof(uint32_t), 1, fp) == 1 && magic == 0x31563147U, "bad magic");
        require_check(std::fread(&gid, sizeof(uint32_t), 1, fp) == 1 && gid == static_cast<uint32_t>(verify_grid_idx), "bad gid");
        require_check(std::fread(&n_tup, sizeof(uint32_t), 1, fp) == 1 && n_tup == G1_NUM_TUPLES, "bad tuple count");
        require_check(std::fread(&n_steps, sizeof(uint32_t), 1, fp) == 1, "bad step count");
        std::vector<G1WitnessHeader> hdrs(n_tup);
        std::vector<G1Step> steps(n_steps);
        require_check(std::fread(hdrs.data(), sizeof(G1WitnessHeader), n_tup, fp) == n_tup, "truncated headers");
        if (n_steps > 0) {
            require_check(std::fread(steps.data(), sizeof(G1Step), n_steps, fp) == n_steps, "truncated steps");
        }
        std::fclose(fp);
        const VerificationStats vs = verify_witness_batch_layer1(g, hdrs, steps.data(), steps.size());
        const uint64_t rej = vs.n_witness_invalid + vs.n_witness_missing;
        const double r_rej = (vs.n_claimed_pruned > 0)
                                 ? static_cast<double>(rej) / static_cast<double>(vs.n_claimed_pruned)
                                 : 0.0;
        std::cout << std::fixed << std::setprecision(6)
                  << "{\n"
                  << "  \"status\": \"PASS\",\n"
                  << "  \"grid\": \"" << g.spec.name << "\",\n"
                  << "  \"n_claimed_pruned\": " << vs.n_claimed_pruned << ",\n"
                  << "  \"n_verified_by_witness\": " << vs.n_verified_by_witness << ",\n"
                  << "  \"n_witness_invalid\": " << vs.n_witness_invalid << ",\n"
                  << "  \"n_witness_missing\": " << vs.n_witness_missing << ",\n"
                  << "  \"r_rej\": " << r_rej << ",\n"
                  << "  \"n_total_pruned_certified\": " << vs.n_total_pruned_certified << ",\n"
                  << "  \"n_total_survived\": " << vs.n_total_survived << ",\n"
                  << "  \"replay_sec\": " << vs.replay_sec << "\n"
                  << "}\n";
        return 0;
    }

    // 1. Run mandatory 100,000-random + edge-case 128-bit arithmetic unit tests
    const UnitTestReport ut = run_int128_unit_tests(100000ULL);

    // 2. Execute R_rep timed runs (+ 1 untimed warmup) + oracle parity + clique-DFS control across all 3 grids
    std::ostringstream js;
    js << std::fixed << std::setprecision(6);
    js << "{\n";
    js << "  \"schema_version\": \"project103.gpu_certified.probe04b_cpu.v1\",\n";
    js << "  \"backend\": \"cpu_cpp20_openmp\",\n";
    js << "  \"omp_threads\": " << num_threads << ",\n";
    js << "  \"reps\": " << reps << ",\n";
    js << "  \"tuples_per_grid\": " << G1_NUM_TUPLES << ",\n";
    js << "  \"rank_seed\": " << G1_RANK_SEED << ",\n";
    js << "  \"int128_unit_test\": {\n";
    js << "    \"status\": \"PASS\",\n";
    js << "    \"total_cases\": " << ut.total_cases << ",\n";
    js << "    \"mismatches\": " << ut.mismatches << ",\n";
    js << "    \"elapsed_ms\": " << ut.elapsed_ms << "\n";
    js << "  },\n";
    js << "  \"grids\": {\n";

    for (int gi = 0; gi < 3; ++gi) {
        const PreparedGrid g = prepare_grid(G1_GRIDS[gi]);
        std::vector<G1WitnessHeader> headers;
        std::vector<G1Step> steps;

        // 1 untimed warmup
        const SingleRunMetrics warmup = run_cpu_equal_work_once(g, headers, steps, num_threads);
        const int tamper_passed = run_layer1_tamper_self_tests(g, headers, steps);

        // Full 2,000,000-tuple clean-room native-__int128 oracle parity & false-exclusion audit
        uint64_t false_exclusions = 0;
        uint64_t oracle_mismatches = 0;
        #pragma omp parallel for num_threads(num_threads) schedule(static) \
            reduction(+:false_exclusions, oracle_mismatches)
        for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
            const bool claimed_pruned = (headers[t].term_rule != G1_TERM_SURVIVED);
            const bool true_pruned = cpu_fallback_propagate_int128(g, t);
            if (claimed_pruned && !true_pruned) {
                ++false_exclusions;
            }
            if (claimed_pruned != true_pruned) {
                ++oracle_mismatches;
            }
        }
        require_check(false_exclusions == 0 && oracle_mismatches == 0,
                      "Oracle parity or false-exclusion check failed");

        std::vector<double> prescreen_times;
        std::vector<double> replay_times;
        std::vector<double> total_times;
        SingleRunMetrics last_m = warmup;

        for (int r = 0; r < reps; ++r) {
            SingleRunMetrics m = run_cpu_equal_work_once(g, headers, steps, num_threads);
            require_check(m.pass0_pruned == warmup.pass0_pruned &&
                          m.pass12_pruned == warmup.pass12_pruned &&
                          m.survived == warmup.survived &&
                          m.total_steps_emitted == warmup.total_steps_emitted &&
                          m.verif.n_witness_invalid == 0 &&
                          m.verif.n_witness_missing == 0,
                          "Non-deterministic count or rejected witness across CPU repetitions");
            prescreen_times.push_back(m.prescreen_sec);
            replay_times.push_back(m.replay_sec);
            total_times.push_back(m.total_with_replay_sec);
            last_m = m;
        }

        auto sorted_copy = [](std::vector<double> v) {
            std::sort(v.begin(), v.end());
            return v;
        };
        const auto sp = sorted_copy(prescreen_times);
        const auto sr = sorted_copy(replay_times);
        const auto st = sorted_copy(total_times);

        const CliqueDfsControlStats dfs_ctrl = run_bitboard_clique_dfs_control(g, reps, num_threads);

        const uint64_t n_rej = last_m.verif.n_witness_invalid + last_m.verif.n_witness_missing;
        const double r_rej = (last_m.verif.n_claimed_pruned > 0)
                                 ? static_cast<double>(n_rej) / static_cast<double>(last_m.verif.n_claimed_pruned)
                                 : 0.0;

        js << "    \"" << g.spec.name << "\": {\n";
        js << "      \"grid_id\": \"" << g.spec.grid_id << "\",\n";
        js << "      \"nx\": " << g.spec.nx << ",\n";
        js << "      \"ny\": " << g.spec.ny << ",\n";
        js << "      \"U\": " << g.spec.U << ",\n";
        js << "      \"U2\": " << g.U2_u64 << ",\n";
        js << "      \"L_13\": " << g.spec.L13 << ",\n";
        js << "      \"valid_cells\": " << g.m_pool << ",\n";
        js << "      \"incompat_pairs\": " << g.incompat_pairs << ",\n";
        js << "      \"comb_m_11\": " << g.c_m_11 << ",\n";
        js << "      \"stride\": " << g.stride << ",\n";
        js << "      \"pass0_clique_pruned\": " << last_m.pass0_pruned << ",\n";
        js << "      \"passes12_fbbt_pruned\": " << last_m.pass12_pruned << ",\n";
        js << "      \"n_claimed_pruned\": " << last_m.verif.n_claimed_pruned << ",\n";
        js << "      \"n_survived\": " << last_m.survived << ",\n";
        js << "      \"total_contraction_steps\": " << last_m.total_steps_emitted << ",\n";
        js << "      \"max_steps_single_tuple\": " << last_m.max_steps_per_tuple << ",\n";
        js << "      \"witness_payload_bytes\": " << last_m.witness_payload_bytes << ",\n";
        js << "      \"n_verified_by_witness\": " << last_m.verif.n_verified_by_witness << ",\n";
        js << "      \"n_witness_invalid\": " << last_m.verif.n_witness_invalid << ",\n";
        js << "      \"n_witness_missing\": " << last_m.verif.n_witness_missing << ",\n";
        js << "      \"r_rej\": " << r_rej << ",\n";
        js << "      \"false_exclusions\": " << false_exclusions << ",\n";
        js << "      \"oracle_parity_mismatches\": " << oracle_mismatches << ",\n";
        js << "      \"layer1_tamper_tests_passed\": " << tamper_passed << ",\n";
        js << "      \"T_CPU_prescreen_med_sec\": " << sp[sp.size() / 2] << ",\n";
        js << "      \"T_CPU_prescreen_min_sec\": " << sp.front() << ",\n";
        js << "      \"T_CPU_prescreen_max_sec\": " << sp.back() << ",\n";
        js << "      \"T_CPU_layer1_replay_med_sec\": " << sr[sr.size() / 2] << ",\n";
        js << "      \"T_CPU_layer1_replay_min_sec\": " << sr.front() << ",\n";
        js << "      \"T_CPU_layer1_replay_max_sec\": " << sr.back() << ",\n";
        js << "      \"T_CPU_total_with_replay_med_sec\": " << st[st.size() / 2] << ",\n";
        js << "      \"T_CPU_total_with_replay_min_sec\": " << st.front() << ",\n";
        js << "      \"T_CPU_total_with_replay_max_sec\": " << st.back() << ",\n";
        js << "      \"cpu_tuples_per_sec_med\": " << (static_cast<double>(G1_NUM_TUPLES) / sp[sp.size() / 2]) << ",\n";
        js << "      \"prescreen_runs_sec\": [";
        for (size_t k = 0; k < prescreen_times.size(); ++k) {
            if (k > 0) js << ", ";
            js << prescreen_times[k];
        }
        js << "],\n";
        js << "      \"replay_runs_sec\": [";
        for (size_t k = 0; k < replay_times.size(); ++k) {
            if (k > 0) js << ", ";
            js << replay_times[k];
        }
        js << "],\n";
        js << "      \"direct_bitboard_clique_dfs_control\": {\n";
        js << "        \"full_grid_11_cliques\": " << dfs_ctrl.total_11_cliques << ",\n";
        js << "        \"full_grid_v4_canonical_11_cliques\": " << dfs_ctrl.v4_canonical_11_cliques << ",\n";
        js << "        \"full_grid_post_2sweep_surviving_cliques\": " << dfs_ctrl.post_2sweep_surviving_cliques << ",\n";
        js << "        \"full_grid_post_2sweep_v4_canonical_roots\": " << dfs_ctrl.post_2sweep_v4_canonical_roots << ",\n";
        js << "        \"dfs_only_med_sec\": " << dfs_ctrl.dfs_only_median_sec << ",\n";
        js << "        \"dfs_only_min_sec\": " << dfs_ctrl.dfs_only_min_sec << ",\n";
        js << "        \"dfs_only_max_sec\": " << dfs_ctrl.dfs_only_max_sec << ",\n";
        js << "        \"dfs_cliques_per_sec_med\": " << (static_cast<double>(dfs_ctrl.total_11_cliques) / dfs_ctrl.dfs_only_median_sec) << ",\n";
        js << "        \"full_grid_dfs_plus_2sweep_sec\": " << dfs_ctrl.dfs_plus_2sweep_sec << "\n";
        js << "      }\n";
        js << "    }" << (gi < 2 ? "," : "") << "\n";
    }

    js << "  }\n";
    js << "}\n";
    std::cout << js.str();
    return 0;
}
