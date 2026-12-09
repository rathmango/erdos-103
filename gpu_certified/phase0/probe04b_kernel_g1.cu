// Phase 0 / Probe 0.4b (Benchmark 2b-ii): Native CUDA C++17 Witness-Emitting Kernel G1
// Prescreener + End-to-End Host OpenMP Exact Layer-1 Witness Replayer (`T_GPU_e2e`).
//
// Project 103 (research/103-gpu) — Spec 007 v11 §§2.3, 3 (Gate P0-3A)
// Compile on Colab A100/H100:
//   nvcc -O3 -std=c++17 -Xcompiler -fopenmp gpu_certified/phase0/probe04b_kernel_g1.cu -o scratch/phase0_gpu/probe04b_kernel_g1_cuda

#include "g1_int128_common.hpp"

#include <cuda_runtime.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#if defined(_OPENMP)
#include <omp.h>
#endif

namespace erdos103 {
namespace g1_cuda {

using namespace erdos103::g1;

static void require_host(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "VERIFICATION_ERROR: " << msg << std::endl;
        std::exit(1);
    }
}

#define CUDA_CHECK(call)                                                                     \
    do {                                                                                     \
        cudaError_t err__ = (call);                                                          \
        if (err__ != cudaSuccess) {                                                          \
            std::cerr << "CUDA_ERROR at " << __FILE__ << ":" << __LINE__ << ": "             \
                      << cudaGetErrorString(err__) << std::endl;                             \
            std::exit(1);                                                                    \
        }                                                                                    \
    } while (0)

// Constant-memory grid tables for zero-latency broadcast across all GPU warps
__constant__ uint32_t c_compat[32];
__constant__ CellBox c_pool_boxes[32];

// ---------------------------------------------------------------------------
// 1. Two-Stage Warp-Compacted CUDA Kernels (Bit-Exact Equal Work to CPU)
// ---------------------------------------------------------------------------

// Stage A: Sealed Pass-0 Clique Filter over all 2,000,000 packed 11-tuples.
// Pruned tuples emit `G1_TERM_CLIQUE_INCOMPAT_PAIR(2 + a, 2 + b)` directly;
// surviving tuples are warp-aggregated into `d_p0_surv_ids` / `d_p0_surv_masks`
// so Stage B executes 2-sweep 128-bit FBBT at 100% SIMD warp utilization.
__global__ void g1_pass0_clique_kernel(
    const uint32_t* __restrict__ d_packed_masks,
    uint32_t num_tuples,
    uint8_t grid_index,
    G1WitnessHeader* __restrict__ d_headers,
    uint32_t* __restrict__ d_p0_surv_ids,
    uint32_t* __restrict__ d_p0_surv_masks,
    uint32_t* __restrict__ d_p0_surv_count
) {
    const uint32_t t = blockIdx.x * blockDim.x + threadIdx.x;
    bool survived_p0 = false;
    uint32_t mask = 0U;

    if (t < num_tuples) {
        mask = d_packed_masks[t];
        uint8_t term_i = 0, term_j = 0;
        if (g1_pass0_clique_check(mask, c_compat, &term_i, &term_j)) {
            d_headers[t] = G1WitnessHeader{
                t,
                0U,
                0U,
                grid_index,
                G1_TERM_CLIQUE_INCOMPAT_PAIR,
                term_i,
                term_j,
                0U,
            };
        } else {
            survived_p0 = true;
        }
    }

    // Warp-aggregated queue append (1 atomicAdd per warp instead of 32)
    const unsigned int active = __activemask();
    const unsigned int surv_ballot = __ballot_sync(active, survived_p0);
    if (surv_ballot == 0U) {
        return;
    }
    const int lane = threadIdx.x & 31;
    const int leader = __ffs(static_cast<int>(surv_ballot)) - 1;
    uint32_t warp_base = 0U;
    if (lane == leader) {
        warp_base = atomicAdd(d_p0_surv_count, static_cast<uint32_t>(__popc(surv_ballot)));
    }
    warp_base = __shfl_sync(active, warp_base, leader);
    if (survived_p0) {
        const unsigned int lower_mask = (1U << lane) - 1U;
        const uint32_t slot = warp_base + static_cast<uint32_t>(__popc(surv_ballot & lower_mask));
        d_p0_surv_ids[slot] = t;
        d_p0_surv_masks[slot] = mask;
    }
}

// Stage B: Sealed Passes 1-2 (2 outer sweeps of `propagate_exact_int`) over compacted
// Pass-0 survivors. Reads `*d_p0_surv_count` directly on device (zero host sync between A & B).
__global__ void g1_passes12_fbbt_kernel(
    const uint32_t* __restrict__ d_p0_surv_ids,
    const uint32_t* __restrict__ d_p0_surv_masks,
    const uint32_t* __restrict__ d_p0_surv_count,
    uint8_t grid_index,
    int64_t U,
    UInt128 L_u128,
    UInt128 U2_u128,
    G1WitnessHeader* __restrict__ d_headers,
    G1Step* __restrict__ d_step_pool,
    uint32_t max_step_pool_capacity,
    uint32_t* __restrict__ d_step_cursor
) {
    const uint32_t total_surv = *d_p0_surv_count;
    const uint32_t stride = blockDim.x * gridDim.x;
    for (uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x; idx < total_surv; idx += stride) {
        const uint32_t t = d_p0_surv_ids[idx];
        const uint32_t mask = d_p0_surv_masks[idx];
        uint8_t tv[11];
        unpack_mask_11(mask, tv);

        G1Step local_steps[G1_MAX_STEPS_PER_TUPLE];
        int nsteps = 0;
        uint8_t term_rule = G1_TERM_SURVIVED;
        uint8_t term_i = 0, term_j = 0;

        const bool pruned = g1_passes12_propagate_2sweeps(
            tv,
            c_pool_boxes,
            U,
            L_u128,
            U2_u128,
            local_steps,
            G1_MAX_STEPS_PER_TUPLE,
            &nsteps,
            &term_rule,
            &term_i,
            &term_j
        );

        if (!pruned) {
            d_headers[t] = G1WitnessHeader{
                t,
                0U,
                0U,
                grid_index,
                G1_TERM_SURVIVED,
                0,
                0,
                0U,
            };
            continue;
        }

        uint32_t step_off = 0U;
        uint16_t stored_steps = 0U;
        uint8_t final_rule = term_rule;

        if (final_rule != G1_TERM_INVALID_OVERFLOW && nsteps > 0) {
            const uint32_t u_nsteps = static_cast<uint32_t>(nsteps);
            step_off = atomicAdd(d_step_cursor, u_nsteps);
            if (step_off <= max_step_pool_capacity && u_nsteps <= max_step_pool_capacity - step_off) {
                for (int s = 0; s < nsteps; ++s) {
                    d_step_pool[step_off + static_cast<uint32_t>(s)] = local_steps[s];
                }
                stored_steps = static_cast<uint16_t>(nsteps);
            } else {
                // Fail-closed arena overflow: mark invalid/missing so Layer-1 CPU falls back!
                step_off = 0U;
                stored_steps = 0U;
                final_rule = G1_TERM_INVALID_OVERFLOW;
            }
        }

        d_headers[t] = G1WitnessHeader{
            t,
            step_off,
            stored_steps,
            grid_index,
            final_rule,
            term_i,
            term_j,
            0U,
        };
    }
}

// ---------------------------------------------------------------------------
// 2. Clean-Room Pure ISO-C++17 192-Bit Signed Limb Arithmetic for Layer-1 Replay
//    (Independent of `UInt128` in `g1_int128_common.hpp` & 100% portable on all nvcc)
// ---------------------------------------------------------------------------

struct BigU192 {
    uint64_t w[3];  // w[0] + w[1]*2^64 + w[2]*2^128
};

static inline BigU192 bu192_zero() {
    return BigU192{{0ULL, 0ULL, 0ULL}};
}

static inline BigU192 bu192_from_u64(uint64_t x) {
    return BigU192{{x, 0ULL, 0ULL}};
}

static inline int bu192_cmp(const BigU192& a, const BigU192& b) {
    for (int i = 2; i >= 0; --i) {
        if (a.w[i] != b.w[i]) {
            return (a.w[i] < b.w[i]) ? -1 : 1;
        }
    }
    return 0;
}

static inline BigU192 bu192_add(const BigU192& a, const BigU192& b) {
    BigU192 r{};
    uint64_t c0 = 0ULL;
    r.w[0] = a.w[0] + b.w[0];
    c0 = (r.w[0] < a.w[0]) ? 1ULL : 0ULL;
    const uint64_t t1 = a.w[1] + b.w[1];
    const uint64_t c1a = (t1 < a.w[1]) ? 1ULL : 0ULL;
    r.w[1] = t1 + c0;
    const uint64_t c1b = (r.w[1] < t1) ? 1ULL : 0ULL;
    r.w[2] = a.w[2] + b.w[2] + c1a + c1b;
    return r;
}

static inline BigU192 bu192_sub(const BigU192& a, const BigU192& b) {
    BigU192 r{};
    const uint64_t b0 = (a.w[0] < b.w[0]) ? 1ULL : 0ULL;
    r.w[0] = a.w[0] - b.w[0];
    const uint64_t b1a = (a.w[1] < b.w[1]) ? 1ULL : 0ULL;
    const uint64_t t1 = a.w[1] - b.w[1];
    const uint64_t b1b = (t1 < b0) ? 1ULL : 0ULL;
    r.w[1] = t1 - b0;
    r.w[2] = a.w[2] - b.w[2] - b1a - b1b;
    return r;
}

// Independent 32-bit limb squaring of non-negative int64_t -> BigU192
static inline BigU192 bu192_sq_u64(uint64_t x) {
    const uint64_t x0 = x & 0xFFFFFFFFULL;
    const uint64_t x1 = x >> 32;
    const uint64_t p0 = x0 * x0;
    const uint64_t p1 = x0 * x1;
    const uint64_t p2 = x1 * x1;
    const uint64_t mid = (p0 >> 32) + ((p1 & 0xFFFFFFFFULL) << 1);
    const uint64_t lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    const uint64_t hi = p2 + ((p1 >> 32) << 1) + (mid >> 32);
    return BigU192{{lo, hi, 0ULL}};
}

// ---------------------------------------------------------------------------
// 3. Host Grid Setup, Independent Layer-1 Witness Replayer & Fallback
// ---------------------------------------------------------------------------

struct PreparedGridHost {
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
    uint32_t compat[32];
};

static PreparedGridHost prepare_grid_host(const G1GridSpec& spec) {
    PreparedGridHost g{};
    g.spec = spec;
    require_host(spec.U > 0 && (spec.U % spec.nx) == 0, "U divisible by nx");
    require_host(((7LL * spec.U) % (4LL * spec.ny)) == 0, "7*U divisible by 4*ny");

    const int64_t dx = spec.U / spec.nx;
    const int64_t dy = (7LL * spec.U) / (4LL * spec.ny);
    const int64_t ymax = (7LL * spec.U) / 8LL;

    g.U2_u64 = static_cast<uint64_t>(spec.U) * static_cast<uint64_t>(spec.U);
    g.L_u128 = u128_from_u64(spec.L13);
    g.U2_u128 = u128_from_u64(g.U2_u64);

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
    int m = 0;
    for (int ix = 0; ix < spec.nx; ++ix) {
        for (int iy = 0; iy < spec.ny; ++iy) {
            const CellBox cb{
                ix * dx,
                (ix + 1) * dx,
                -ymax + iy * dy,
                -ymax + (iy + 1) * dy,
            };
            if (cell_pair_possible(cb, end0, g.L_u128, g.U2_u128) &&
                cell_pair_possible(cb, end1, g.L_u128, g.U2_u128)) {
                require_host(m < 32, "pool overflow");
                g.pool_boxes[m++] = cb;
            }
        }
    }
    g.m_pool = m;
    require_host(g.m_pool == spec.expected_valid_cells, "valid_cells mismatch");

    int incompat = 0;
    for (int a = 0; a < m; ++a) g.compat[a] = 0U;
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
    require_host(g.incompat_pairs == spec.expected_incompat_pairs, "incompat_pairs mismatch");

    g.c_m_11 = g.binom[m][11];
    g.stride = g.c_m_11 / static_cast<uint64_t>(G1_NUM_TUPLES);
    require_host(g.c_m_11 == spec.expected_c_m_11 && g.stride == spec.expected_stride, "C(m,11)/stride mismatch");
    return g;
}

static bool cpu_fallback_propagate_host(const PreparedGridHost& g, uint32_t t) {
    const uint64_t r_t = (G1_RANK_SEED + static_cast<uint64_t>(t) * g.stride) % g.c_m_11;
    uint8_t tv[11];
    const uint32_t mask = unrank_lex_11(r_t, g.m_pool, g.binom, tv);
    uint8_t pi = 0, pj = 0;
    if (g1_pass0_clique_check(mask, g.compat, &pi, &pj)) {
        return true;
    }
    G1Step dummy_steps[G1_MAX_STEPS_PER_TUPLE];
    int nsteps = 0;
    uint8_t tr = 0, ti = 0, tj = 0;
    return g1_passes12_propagate_2sweeps(
        tv, g.pool_boxes, g.spec.U, g.L_u128, g.U2_u128,
        dummy_steps, G1_MAX_STEPS_PER_TUPLE, &nsteps, &tr, &ti, &tj
    ) && (tr != G1_TERM_INVALID_OVERFLOW);
}

// Clean-room Layer-1 Exact Witness Replayer using 192-bit checked arithmetic (`BigU192`)
static bool verify_single_g1_witness_layer1_host(
    const PreparedGridHost& g,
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

    const uint64_t r_t = (G1_RANK_SEED + static_cast<uint64_t>(expected_t) * g.stride) % g.c_m_11;
    uint8_t tv[11];
    (void)unrank_lex_11(r_t, g.m_pool, g.binom, tv);

    int64_t bx[13][2][2];
    bx[0][0][0] = 0; bx[0][0][1] = 0; bx[0][1][0] = 0; bx[0][1][1] = 0;
    bx[1][0][0] = g.spec.U; bx[1][0][1] = g.spec.U; bx[1][1][0] = 0; bx[1][1][1] = 0;
    for (int s = 0; s < 11; ++s) {
        const CellBox& cb = g.pool_boxes[tv[s]];
        bx[2 + s][0][0] = cb.x_lo; bx[2 + s][0][1] = cb.x_hi;
        bx[2 + s][1][0] = cb.y_lo; bx[2 + s][1][1] = cb.y_hi;
    }

    const BigU192 L_target = bu192_from_u64(g.spec.L13);
    const BigU192 U2_target = bu192_from_u64(g.U2_u64);

    for (size_t s = 0; s < nst; ++s) {
        const G1Step& st = step_pool[off + s];
        if (st.i >= 13 || st.j >= 13 || st.i == st.j) {
            return false;
        }
        const int pi = st.i, pj = st.j;
        if (!coords_in_safe_range(bx[pi][0][0], bx[pi][0][1]) ||
            !coords_in_safe_range(bx[pi][1][0], bx[pi][1][1]) ||
            !coords_in_safe_range(bx[pj][0][0], bx[pj][0][1]) ||
            !coords_in_safe_range(bx[pj][1][0], bx[pj][1][1])) {
            return false;
        }

        if (st.rule_id == G1_RULE_CLIQUE_INCOMPAT) {
            if (bx[pi][0][0] > bx[pi][0][1] || bx[pi][1][0] > bx[pi][1][1] ||
                bx[pj][0][0] > bx[pj][0][1] || bx[pj][1][0] > bx[pj][1][1]) {
                return false;
            }
            const int64_t nx = iv_gap(bx[pi][0][0], bx[pi][0][1], bx[pj][0][0], bx[pj][0][1]);
            const int64_t ny = iv_gap(bx[pi][1][0], bx[pi][1][1], bx[pj][1][0], bx[pj][1][1]);
            const int64_t fx = iv_reach(bx[pi][0][0], bx[pi][0][1], bx[pj][0][0], bx[pj][0][1]);
            const int64_t fy = iv_reach(bx[pi][1][0], bx[pi][1][1], bx[pj][1][0], bx[pj][1][1]);
            if (fx < 0 || fy < 0) return false;
            const BigU192 dmin2 = bu192_add(bu192_sq_u64(static_cast<uint64_t>(nx)),
                                            bu192_sq_u64(static_cast<uint64_t>(ny)));
            const BigU192 dmax2 = bu192_add(bu192_sq_u64(static_cast<uint64_t>(fx)),
                                            bu192_sq_u64(static_cast<uint64_t>(fy)));
            if (!(bu192_cmp(dmin2, U2_target) > 0 || bu192_cmp(dmax2, L_target) < 0)) {
                return false;
            }
        } else if (st.rule_id == G1_RULE_NARROW_UPPER) {
            if (st.axis > 1) return false;
            const int ax = st.axis, oax = 1 - ax;
            if (bx[pi][ax][0] > bx[pi][ax][1] || bx[pi][oax][0] > bx[pi][oax][1] ||
                bx[pj][ax][0] > bx[pj][ax][1] || bx[pj][oax][0] > bx[pj][oax][1]) {
                return false;
            }
            const int64_t min_o = iv_gap(bx[pi][oax][0], bx[pi][oax][1],
                                         bx[pj][oax][0], bx[pj][oax][1]);
            const BigU192 min_o2 = bu192_sq_u64(static_cast<uint64_t>(min_o));
            if (bu192_cmp(min_o2, U2_target) > 0) return false;
            const BigU192 rem_hi = bu192_sub(U2_target, min_o2);
            const uint64_t k = static_cast<uint64_t>(st.k_int);
            const bool rem_is_zero = (bu192_cmp(rem_hi, bu192_zero()) == 0);
            bool k_ok = false;
            if (k == 0ULL) {
                k_ok = rem_is_zero;
            } else {
                const BigU192 km1_sq = bu192_sq_u64(k - 1ULL);
                const BigU192 k_sq = bu192_sq_u64(k);
                k_ok = (bu192_cmp(km1_sq, rem_hi) < 0) && (bu192_cmp(rem_hi, k_sq) <= 0);
            }
            if (!k_ok) return false;

            const int64_t ki = static_cast<int64_t>(k);
            const int64_t a = bx[pi][ax][0], b = bx[pi][ax][1];
            const int64_t c = bx[pj][ax][0], d = bx[pj][ax][1];
            const int64_t u = std::max(a, c - ki);
            const int64_t v = std::min(b, d + ki);
            if (!coords_in_safe_range(u, v)) return false;
            bx[pi][ax][0] = u;
            bx[pi][ax][1] = v;
        } else if (st.rule_id == G1_RULE_NARROW_LOWER) {
            if (st.axis > 1) return false;
            const int ax = st.axis, oax = 1 - ax;
            if (bx[pi][ax][0] > bx[pi][ax][1] || bx[pi][oax][0] > bx[pi][oax][1] ||
                bx[pj][ax][0] > bx[pj][ax][1] || bx[pj][oax][0] > bx[pj][oax][1]) {
                return false;
            }
            const int64_t max_o = iv_reach(bx[pi][oax][0], bx[pi][oax][1],
                                           bx[pj][oax][0], bx[pj][oax][1]);
            if (max_o < 0) return false;
            const BigU192 max_o2 = bu192_sq_u64(static_cast<uint64_t>(max_o));
            if (bu192_cmp(max_o2, L_target) >= 0) return false;
            const BigU192 z = bu192_sub(L_target, max_o2);
            const uint64_t k = static_cast<uint64_t>(st.k_int);
            const BigU192 k_sq = bu192_sq_u64(k);
            const BigU192 kp1_sq = bu192_sq_u64(k + 1ULL);
            if (!(bu192_cmp(k_sq, z) <= 0 && bu192_cmp(z, kp1_sq) < 0)) {
                return false;
            }
            const int64_t ki = static_cast<int64_t>(k);
            const int64_t a = bx[pi][ax][0], b = bx[pi][ax][1];
            const int64_t c = bx[pj][ax][0], d = bx[pj][ax][1];
            int64_t u = a, v = b;
            if (b - c < ki && d - ki < v) v = d - ki;
            if (d - a < ki && c + ki > u) u = c + ki;
            if (!coords_in_safe_range(u, v)) return false;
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
    if (bx[ti][0][0] > bx[ti][0][1] || bx[ti][1][0] > bx[ti][1][1] ||
        bx[tj][0][0] > bx[tj][0][1] || bx[tj][1][0] > bx[tj][1][1]) {
        return false;
    }
    const int64_t nx = iv_gap(bx[ti][0][0], bx[ti][0][1], bx[tj][0][0], bx[tj][0][1]);
    const int64_t ny = iv_gap(bx[ti][1][0], bx[ti][1][1], bx[tj][1][0], bx[tj][1][1]);
    const int64_t fx = iv_reach(bx[ti][0][0], bx[ti][0][1], bx[tj][0][0], bx[tj][0][1]);
    const int64_t fy = iv_reach(bx[ti][1][0], bx[ti][1][1], bx[tj][1][0], bx[tj][1][1]);
    if (fx < 0 || fy < 0) return false;

    const BigU192 dmin2 = bu192_add(bu192_sq_u64(static_cast<uint64_t>(nx)),
                                    bu192_sq_u64(static_cast<uint64_t>(ny)));
    const BigU192 dmax2 = bu192_add(bu192_sq_u64(static_cast<uint64_t>(fx)),
                                    bu192_sq_u64(static_cast<uint64_t>(fy)));

    if (hdr.term_rule == G1_TERM_GAP_GT_U2) {
        return bu192_cmp(dmin2, U2_target) > 0;
    }
    if (hdr.term_rule == G1_TERM_REACH_LT_L) {
        return bu192_cmp(dmax2, L_target) < 0;
    }
    if (hdr.term_rule == G1_TERM_CLIQUE_INCOMPAT_PAIR) {
        return (hdr.num_steps == 0) &&
               (bu192_cmp(dmin2, U2_target) > 0 || bu192_cmp(dmax2, L_target) < 0);
    }
    return false;
}

// ---------------------------------------------------------------------------
// 4. End-to-End CUDA Execution Harness (`T_GPU_e2e` Critical-Path Protocol)
// ---------------------------------------------------------------------------

struct CudaE2ERunMetrics {
    double e2e_sec;
    double pack_sec;
    double h2d_sec;
    double kernel_sec;
    double d2h_sec;
    double layer1_replay_sec;
    uint64_t pass0_pruned;
    uint64_t pass12_pruned;
    uint64_t n_gpu_claimed_pruned;
    uint64_t n_survived;
    uint64_t n_verified_by_witness;
    uint64_t n_witness_invalid;
    uint64_t n_witness_missing;
    uint64_t n_fallback_pruned;
    uint64_t total_steps_emitted;
    size_t witness_payload_bytes;
};

struct CudaBuffers {
    uint32_t max_step_pool_cap;
    uint32_t* h_packed_masks;
    G1WitnessHeader* h_headers;
    G1Step* h_step_pool;
    uint32_t* h_counters;  // [0] = p0_surv_count, [1] = step_cursor

    uint32_t* d_packed_masks;
    G1WitnessHeader* d_headers;
    G1Step* d_step_pool;
    uint32_t* d_p0_surv_ids;
    uint32_t* d_p0_surv_masks;
    uint32_t* d_counters;  // [0] = p0_surv_count, [1] = step_cursor

    cudaStream_t stream;
    size_t allocated_vram_bytes;
};

static CudaBuffers alloc_cuda_buffers(uint32_t max_step_pool_cap = 16000000U) {
    CudaBuffers b{};
    b.max_step_pool_cap = max_step_pool_cap;

    CUDA_CHECK(cudaHostAlloc(&b.h_packed_masks, G1_NUM_TUPLES * sizeof(uint32_t), cudaHostAllocDefault));
    CUDA_CHECK(cudaHostAlloc(&b.h_headers, G1_NUM_TUPLES * sizeof(G1WitnessHeader), cudaHostAllocDefault));
    CUDA_CHECK(cudaHostAlloc(&b.h_step_pool, max_step_pool_cap * sizeof(G1Step), cudaHostAllocDefault));
    CUDA_CHECK(cudaHostAlloc(&b.h_counters, 2 * sizeof(uint32_t), cudaHostAllocDefault));

    CUDA_CHECK(cudaMalloc(&b.d_packed_masks, G1_NUM_TUPLES * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&b.d_headers, G1_NUM_TUPLES * sizeof(G1WitnessHeader)));
    CUDA_CHECK(cudaMalloc(&b.d_step_pool, max_step_pool_cap * sizeof(G1Step)));
    CUDA_CHECK(cudaMalloc(&b.d_p0_surv_ids, G1_NUM_TUPLES * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&b.d_p0_surv_masks, G1_NUM_TUPLES * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&b.d_counters, 2 * sizeof(uint32_t)));
    CUDA_CHECK(cudaStreamCreate(&b.stream));

    b.allocated_vram_bytes =
        G1_NUM_TUPLES * sizeof(uint32_t) * 3 +
        G1_NUM_TUPLES * sizeof(G1WitnessHeader) +
        max_step_pool_cap * sizeof(G1Step) +
        2 * sizeof(uint32_t);
    return b;
}

static void free_cuda_buffers(CudaBuffers& b) {
    cudaStreamDestroy(b.stream);
    cudaFree(b.d_packed_masks);
    cudaFree(b.d_headers);
    cudaFree(b.d_step_pool);
    cudaFree(b.d_p0_surv_ids);
    cudaFree(b.d_p0_surv_masks);
    cudaFree(b.d_counters);
    cudaFreeHost(b.h_packed_masks);
    cudaFreeHost(b.h_headers);
    cudaFreeHost(b.h_step_pool);
    cudaFreeHost(b.h_counters);
}

static CudaE2ERunMetrics run_cuda_e2e_once(
    const PreparedGridHost& g,
    CudaBuffers& buf,
    int host_threads
) {
    // Load constant memory tables for this grid before timed tuple loop
    CUDA_CHECK(cudaMemcpyToSymbol(c_compat, g.compat, sizeof(g.compat)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_pool_boxes, g.pool_boxes, sizeof(g.pool_boxes)));
    CUDA_CHECK(cudaDeviceSynchronize());

    // === CRITICAL-PATH WALL-CLOCK START (`T_GPU_e2e`) ===
    const auto t_e2e_0 = std::chrono::steady_clock::now();

    // 1. Tuple generation & packing on host into pinned buffer
    #pragma omp parallel for num_threads(host_threads) schedule(static)
    for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
        const uint64_t r_t = (G1_RANK_SEED + static_cast<uint64_t>(t) * g.stride) % g.c_m_11;
        uint8_t tv[11];
        buf.h_packed_masks[t] = unrank_lex_11(r_t, g.m_pool, g.binom, tv);
    }
    const auto t_after_pack = std::chrono::steady_clock::now();

    // 2. H2D transfer + counter reset
    CUDA_CHECK(cudaMemsetAsync(buf.d_counters, 0, 2 * sizeof(uint32_t), buf.stream));
    CUDA_CHECK(cudaMemcpyAsync(
        buf.d_packed_masks,
        buf.h_packed_masks,
        G1_NUM_TUPLES * sizeof(uint32_t),
        cudaMemcpyHostToDevice,
        buf.stream
    ));
    CUDA_CHECK(cudaStreamSynchronize(buf.stream));
    const auto t_after_h2d = std::chrono::steady_clock::now();

    // 3. Two-stage GPU kernel execution (Pass 0 + compacted 2-sweep FBBT)
    const uint32_t block_sz = 256U;
    const uint32_t grid_p0 = (G1_NUM_TUPLES + block_sz - 1U) / block_sz;
    g1_pass0_clique_kernel<<<grid_p0, block_sz, 0, buf.stream>>>(
        buf.d_packed_masks,
        G1_NUM_TUPLES,
        g.spec.grid_index,
        buf.d_headers,
        buf.d_p0_surv_ids,
        buf.d_p0_surv_masks,
        &buf.d_counters[0]
    );

    const uint32_t grid_p12 = 1024U;
    g1_passes12_fbbt_kernel<<<grid_p12, block_sz, 0, buf.stream>>>(
        buf.d_p0_surv_ids,
        buf.d_p0_surv_masks,
        &buf.d_counters[0],
        g.spec.grid_index,
        g.spec.U,
        g.L_u128,
        g.U2_u128,
        buf.d_headers,
        buf.d_step_pool,
        buf.max_step_pool_cap,
        &buf.d_counters[1]
    );
    CUDA_CHECK(cudaGetLastError());
    CUDA_CHECK(cudaStreamSynchronize(buf.stream));
    const auto t_after_kernel = std::chrono::steady_clock::now();

    // 4. D2H transfer of witness headers + used prefix of contraction step arena
    CUDA_CHECK(cudaMemcpyAsync(
        buf.h_counters,
        buf.d_counters,
        2 * sizeof(uint32_t),
        cudaMemcpyDeviceToHost,
        buf.stream
    ));
    CUDA_CHECK(cudaMemcpyAsync(
        buf.h_headers,
        buf.d_headers,
        G1_NUM_TUPLES * sizeof(G1WitnessHeader),
        cudaMemcpyDeviceToHost,
        buf.stream
    ));
    CUDA_CHECK(cudaStreamSynchronize(buf.stream));

    const uint32_t raw_step_cursor = buf.h_counters[1];
    const uint32_t used_steps = std::min(raw_step_cursor, buf.max_step_pool_cap);
    if (used_steps > 0U) {
        CUDA_CHECK(cudaMemcpyAsync(
            buf.h_step_pool,
            buf.d_step_pool,
            used_steps * sizeof(G1Step),
            cudaMemcpyDeviceToHost,
            buf.stream
        ));
        CUDA_CHECK(cudaStreamSynchronize(buf.stream));
    }
    const auto t_after_d2h = std::chrono::steady_clock::now();

    // 5. OpenMP Exact CPU Layer-1 Witness Replay + Exact CPU Fallback on any invalid/missing witness
    uint64_t p0_pruned = 0;
    uint64_t p12_pruned = 0;
    uint64_t claimed_pruned = 0;
    uint64_t survived = 0;
    uint64_t verified_by_wit = 0;
    uint64_t wit_invalid = 0;
    uint64_t wit_missing = 0;
    uint64_t fb_pruned = 0;

    #pragma omp parallel for num_threads(host_threads) schedule(static) \
        reduction(+:p0_pruned, p12_pruned, claimed_pruned, survived, verified_by_wit, wit_invalid, wit_missing, fb_pruned)
    for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
        const G1WitnessHeader& hdr = buf.h_headers[t];
        if (hdr.term_rule == G1_TERM_SURVIVED) {
            ++survived;
            continue;
        }
        ++claimed_pruned;
        if (hdr.term_rule == G1_TERM_CLIQUE_INCOMPAT_PAIR) {
            ++p0_pruned;
        } else {
            ++p12_pruned;
        }
        if (hdr.term_rule == G1_TERM_INVALID_OVERFLOW) {
            ++wit_missing;
            if (cpu_fallback_propagate_host(g, t)) {
                ++fb_pruned;
            } else {
                ++survived;
            }
            continue;
        }
        if (verify_single_g1_witness_layer1_host(g, t, hdr, buf.h_step_pool, used_steps)) {
            ++verified_by_wit;
        } else {
            ++wit_invalid;
            if (cpu_fallback_propagate_host(g, t)) {
                ++fb_pruned;
            } else {
                ++survived;
            }
        }
    }

    const auto t_e2e_1 = std::chrono::steady_clock::now();
    // === CRITICAL-PATH WALL-CLOCK END (`T_GPU_e2e`) ===

    const size_t payload_bytes =
        static_cast<size_t>(G1_NUM_TUPLES) * sizeof(G1WitnessHeader) +
        static_cast<size_t>(used_steps) * sizeof(G1Step);

    return CudaE2ERunMetrics{
        std::chrono::duration<double>(t_e2e_1 - t_e2e_0).count(),
        std::chrono::duration<double>(t_after_pack - t_e2e_0).count(),
        std::chrono::duration<double>(t_after_h2d - t_after_pack).count(),
        std::chrono::duration<double>(t_after_kernel - t_after_h2d).count(),
        std::chrono::duration<double>(t_after_d2h - t_after_kernel).count(),
        std::chrono::duration<double>(t_e2e_1 - t_after_d2h).count(),
        p0_pruned,
        p12_pruned,
        claimed_pruned,
        survived,
        verified_by_wit,
        wit_invalid,
        wit_missing,
        fb_pruned,
        static_cast<uint64_t>(used_steps),
        payload_bytes,
    };
}

}  // namespace g1_cuda
}  // namespace erdos103

int main(int argc, char** argv) {
    using namespace erdos103::g1;
    using namespace erdos103::g1_cuda;

    int reps = 5;
    int host_threads = 1;
#if defined(_OPENMP)
    host_threads = omp_get_max_threads();
#endif
    std::string dump_dir;

    for (int i = 1; i < argc; ++i) {
        const std::string arg = argv[i];
        if (arg == "--reps" && i + 1 < argc) {
            reps = std::atoi(argv[++i]);
        } else if (arg == "--threads" && i + 1 < argc) {
            host_threads = std::atoi(argv[++i]);
        } else if (arg == "--dump-witness-dir" && i + 1 < argc) {
            dump_dir = argv[++i];
        } else {
            std::cerr << "Unknown or incomplete CLI flag: " << arg << std::endl;
            return 1;
        }
    }
    require_host(reps >= 1 && host_threads >= 1, "reps and threads must be >= 1");

    int dev_count = 0;
    CUDA_CHECK(cudaGetDeviceCount(&dev_count));
    require_host(dev_count > 0, "No CUDA GPU devices detected");
    CUDA_CHECK(cudaSetDevice(0));

    cudaDeviceProp props{};
    CUDA_CHECK(cudaGetDeviceProperties(&props, 0));
    int runtime_ver = 0, driver_ver = 0;
    CUDA_CHECK(cudaRuntimeGetVersion(&runtime_ver));
    CUDA_CHECK(cudaDriverGetVersion(&driver_ver));

    CudaBuffers buf = alloc_cuda_buffers(16000000U);
    const double peak_vram_mib = static_cast<double>(buf.allocated_vram_bytes) / (1024.0 * 1024.0);

    std::ostringstream js;
    js << std::fixed << std::setprecision(6);
    js << "{\n";
    js << "  \"schema_version\": \"project103.gpu_certified.probe04b_cuda.v1\",\n";
    js << "  \"backend\": \"cuda_cpp17_kernel_g1\",\n";
    js << "  \"gpu_sku\": \"" << props.name << "\",\n";
    js << "  \"compute_capability\": \"" << props.major << "." << props.minor << "\",\n";
    js << "  \"sm_count\": " << props.multiProcessorCount << ",\n";
    js << "  \"vram_gib\": " << (static_cast<double>(props.totalGlobalMem) / (1024.0 * 1024.0 * 1024.0)) << ",\n";
    js << "  \"cuda_runtime_version\": " << runtime_ver << ",\n";
    js << "  \"cuda_driver_version\": " << driver_ver << ",\n";
    js << "  \"gpu_peak_memory_mib\": " << peak_vram_mib << ",\n";
    js << "  \"host_omp_threads\": " << host_threads << ",\n";
    js << "  \"reps\": " << reps << ",\n";
    js << "  \"tuples_per_grid\": " << G1_NUM_TUPLES << ",\n";
    js << "  \"rank_seed\": " << G1_RANK_SEED << ",\n";
    js << "  \"grids\": {\n";

    for (int gi = 0; gi < 3; ++gi) {
        const PreparedGridHost g = prepare_grid_host(G1_GRIDS[gi]);

        // 1 untimed warmup
        const CudaE2ERunMetrics warmup = run_cuda_e2e_once(g, buf, host_threads);

        // Exact CPU oracle parity & 0 false-exclusions audit across all 2,000,000 GPU decisions
        uint64_t false_exclusions = 0;
        uint64_t oracle_mismatches = 0;
        #pragma omp parallel for num_threads(host_threads) schedule(static) \
            reduction(+:false_exclusions, oracle_mismatches)
        for (uint32_t t = 0; t < G1_NUM_TUPLES; ++t) {
            const bool gpu_pruned = (buf.h_headers[t].term_rule != G1_TERM_SURVIVED);
            const bool cpu_pruned = cpu_fallback_propagate_host(g, t);
            if (gpu_pruned && !cpu_pruned) {
                ++false_exclusions;
            }
            if (gpu_pruned != cpu_pruned) {
                ++oracle_mismatches;
            }
        }
        require_host(false_exclusions == 0 && oracle_mismatches == 0,
                     "GPU vs exact CPU oracle parity/false-exclusion check failed");

        std::vector<double> e2e_times, pack_times, h2d_times, kern_times, d2h_times, rep_times;
        CudaE2ERunMetrics last_m = warmup;
        for (int r = 0; r < reps; ++r) {
            CudaE2ERunMetrics m = run_cuda_e2e_once(g, buf, host_threads);
            require_host(m.pass0_pruned == warmup.pass0_pruned &&
                         m.pass12_pruned == warmup.pass12_pruned &&
                         m.n_survived == warmup.n_survived &&
                         m.total_steps_emitted == warmup.total_steps_emitted,
                         "Non-deterministic GPU output across repetitions");
            e2e_times.push_back(m.e2e_sec);
            pack_times.push_back(m.pack_sec);
            h2d_times.push_back(m.h2d_sec);
            kern_times.push_back(m.kernel_sec);
            d2h_times.push_back(m.d2h_sec);
            rep_times.push_back(m.layer1_replay_sec);
            last_m = m;
        }

        if (!dump_dir.empty()) {
            const std::string bin_path = dump_dir + "/g1_witness_" + g.spec.name + ".bin";
            FILE* fp = std::fopen(bin_path.c_str(), "wb");
            require_host(fp != nullptr, "failed to write binary witness dump");
            const uint32_t magic = 0x31563147U;
            const uint32_t gid = g.spec.grid_index;
            const uint32_t ntup = G1_NUM_TUPLES;
            const uint32_t nst = static_cast<uint32_t>(last_m.total_steps_emitted);
            std::fwrite(&magic, sizeof(uint32_t), 1, fp);
            std::fwrite(&gid, sizeof(uint32_t), 1, fp);
            std::fwrite(&ntup, sizeof(uint32_t), 1, fp);
            std::fwrite(&nst, sizeof(uint32_t), 1, fp);
            std::fwrite(buf.h_headers, sizeof(G1WitnessHeader), ntup, fp);
            if (nst > 0) {
                std::fwrite(buf.h_step_pool, sizeof(G1Step), nst, fp);
            }
            std::fclose(fp);
        }

        auto sorted_copy = [](std::vector<double> v) {
            std::sort(v.begin(), v.end());
            return v;
        };
        const auto s_e2e = sorted_copy(e2e_times);
        const auto s_pack = sorted_copy(pack_times);
        const auto s_h2d = sorted_copy(h2d_times);
        const auto s_kern = sorted_copy(kern_times);
        const auto s_d2h = sorted_copy(d2h_times);
        const auto s_rep = sorted_copy(rep_times);

        const uint64_t n_rej = last_m.n_witness_invalid + last_m.n_witness_missing;
        const double r_rej = (last_m.n_gpu_claimed_pruned > 0)
                                 ? static_cast<double>(n_rej) / static_cast<double>(last_m.n_gpu_claimed_pruned)
                                 : 0.0;

        js << "    \"" << g.spec.name << "\": {\n";
        js << "      \"grid_id\": \"" << g.spec.grid_id << "\",\n";
        js << "      \"valid_cells\": " << g.m_pool << ",\n";
        js << "      \"incompat_pairs\": " << g.incompat_pairs << ",\n";
        js << "      \"comb_m_11\": " << g.c_m_11 << ",\n";
        js << "      \"stride\": " << g.stride << ",\n";
        js << "      \"pass0_clique_pruned\": " << last_m.pass0_pruned << ",\n";
        js << "      \"passes12_fbbt_pruned\": " << last_m.pass12_pruned << ",\n";
        js << "      \"n_gpu_claimed_pruned\": " << last_m.n_gpu_claimed_pruned << ",\n";
        js << "      \"n_survived\": " << last_m.n_survived << ",\n";
        js << "      \"total_contraction_steps\": " << last_m.total_steps_emitted << ",\n";
        js << "      \"witness_payload_bytes\": " << last_m.witness_payload_bytes << ",\n";
        js << "      \"n_verified_by_witness\": " << last_m.n_verified_by_witness << ",\n";
        js << "      \"n_witness_invalid\": " << last_m.n_witness_invalid << ",\n";
        js << "      \"n_witness_missing\": " << last_m.n_witness_missing << ",\n";
        js << "      \"n_fallback_pruned\": " << last_m.n_fallback_pruned << ",\n";
        js << "      \"r_rej\": " << r_rej << ",\n";
        js << "      \"false_exclusions\": " << false_exclusions << ",\n";
        js << "      \"oracle_parity_mismatches\": " << oracle_mismatches << ",\n";
        js << "      \"T_GPU_e2e_med_sec\": " << s_e2e[s_e2e.size() / 2] << ",\n";
        js << "      \"T_GPU_e2e_min_sec\": " << s_e2e.front() << ",\n";
        js << "      \"T_GPU_e2e_max_sec\": " << s_e2e.back() << ",\n";
        js << "      \"stage_medians_sec\": {\n";
        js << "        \"tuple_pack_med_sec\": " << s_pack[s_pack.size() / 2] << ",\n";
        js << "        \"h2d_med_sec\": " << s_h2d[s_h2d.size() / 2] << ",\n";
        js << "        \"gpu_kernel_med_sec\": " << s_kern[s_kern.size() / 2] << ",\n";
        js << "        \"d2h_med_sec\": " << s_d2h[s_d2h.size() / 2] << ",\n";
        js << "        \"cpu_layer1_replay_med_sec\": " << s_rep[s_rep.size() / 2] << "\n";
        js << "      },\n";
        js << "      \"e2e_runs_sec\": [";
        for (size_t k = 0; k < e2e_times.size(); ++k) {
            if (k > 0) js << ", ";
            js << e2e_times[k];
        }
        js << "]\n";
        js << "    }" << (gi < 2 ? "," : "") << "\n";
    }

    js << "  }\n";
    js << "}\n";

    free_cuda_buffers(buf);
    std::cout << js.str();
    return 0;
}
