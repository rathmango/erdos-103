#pragma once
/**
 * exact_kernel.hpp — Layer-1 exact integer/rational geometry & certificate replay
 * primitives in C++20 (`__int128` checked arithmetic, zero float trust).
 *
 * Matches `proofs/n11_exact/verify_n11_certificate.py`,
 * `papers_local/huang_2026/zenodo_v1/ppl083_verify.py`, and
 * `gpu_certified/colab/benchmark0_colab_probe.py` 100% verbatim.
 */

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <map>
#include <string>
#include <sys/resource.h>
#include <utility>
#include <vector>

#ifdef __APPLE__
#include <mach/mach.h>
#endif

#include "exact_bigint.hpp"
#include "json_arena.hpp"

namespace p103 {

using i128 = __int128;
using u128 = unsigned __int128;

constexpr int MAX_N = 16;
constexpr int64_t DEFAULT_U = 1LL << 25;  // 33,554,432
constexpr int64_t DEFAULT_U2 = DEFAULT_U * DEFAULT_U;

// ---------------------------------------------------------------------------
// Checked 128-bit Integer Arithmetic (Zero Silent Overflow!)
// ---------------------------------------------------------------------------

inline i128 add128(i128 a, i128 b) {
    i128 r = 0;
    if (__builtin_add_overflow(a, b, &r)) {
        throw VerifyError("Checked __int128 addition overflow");
    }
    return r;
}

inline i128 sub128(i128 a, i128 b) {
    i128 r = 0;
    if (__builtin_sub_overflow(a, b, &r)) {
        throw VerifyError("Checked __int128 subtraction overflow");
    }
    return r;
}

inline i128 mul128(i128 a, i128 b) {
    i128 r = 0;
    if (__builtin_mul_overflow(a, b, &r)) {
        throw VerifyError("Checked __int128 multiplication overflow");
    }
    return r;
}

inline i128 abs128(i128 a) {
    if (a >= 0) return a;
    return sub128(0, a);
}

inline double get_peak_rss_mib() {
#ifdef __APPLE__
    mach_task_basic_info_data_t info{};
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO,
                  reinterpret_cast<task_info_t>(&info), &count) == KERN_SUCCESS) {
        if (info.resident_size_max > 0) {
            return static_cast<double>(info.resident_size_max) / (1024.0 * 1024.0);
        }
    }
    struct rusage ru{};
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        return static_cast<double>(ru.ru_maxrss) / (1024.0 * 1024.0);
    }
    return 0.0;
#else
    struct rusage ru{};
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        return static_cast<double>(ru.ru_maxrss) / 1024.0;
    }
    return 0.0;
#endif
}

// ---------------------------------------------------------------------------
// Exact Closed Integer Boxes & Interval Propagation (Zero Float Trust!)
// ---------------------------------------------------------------------------

struct Seg {
    int64_t lo = 0;
    int64_t hi = 0;
    bool operator==(const Seg& o) const { return lo == o.lo && hi == o.hi; }
    bool operator!=(const Seg& o) const { return lo != o.lo || hi != o.hi; }
};

struct PtBox {
    Seg x;
    Seg y;
    const Seg& operator[](int axis) const { return axis == 0 ? x : y; }
    Seg& operator[](int axis) { return axis == 0 ? x : y; }
    bool operator==(const PtBox& o) const { return x == o.x && y == o.y; }
    bool operator!=(const PtBox& o) const { return x != o.x || y != o.y; }
};

struct BoxState {
    int n = 0;
    std::array<PtBox, MAX_N> pts{};
};

inline int64_t gap_seg(const Seg& a, const Seg& b) {
    int64_t d1 = a.lo - b.hi;
    int64_t d2 = b.lo - a.hi;
    int64_t m = d1 > d2 ? d1 : d2;
    return m > 0 ? m : 0;
}

inline int64_t reach_seg(const Seg& a, const Seg& b) {
    int64_t d1 = a.hi - b.lo;
    int64_t d2 = b.hi - a.lo;
    return d1 > d2 ? d1 : d2;
}

inline bool possible_box(const PtBox& p, const PtBox& q, int64_t lo, int64_t hi) {
    i128 nx = gap_seg(p.x, q.x);
    i128 ny = gap_seg(p.y, q.y);
    if (add128(mul128(nx, nx), mul128(ny, ny)) > static_cast<i128>(hi)) return false;
    i128 fx = reach_seg(p.x, q.x);
    i128 fy = reach_seg(p.y, q.y);
    return add128(mul128(fx, fx), mul128(fy, fy)) >= static_cast<i128>(lo);
}

// 100% pure-integer verified floor(sqrt(x)) for x >= 0
inline int64_t exact_isqrt(int64_t x) {
    if (x <= 0) return 0;
    uint64_t ux = static_cast<uint64_t>(x);
    uint64_t r = static_cast<uint64_t>(std::sqrt(static_cast<double>(ux)));
    while (static_cast<u128>(r + 1) * static_cast<u128>(r + 1) <= static_cast<u128>(ux)) {
        ++r;
    }
    while (static_cast<u128>(r) * static_cast<u128>(r) > static_cast<u128>(ux)) {
        --r;
    }
    return static_cast<int64_t>(r);
}

inline int64_t exact_ceil_isqrt(int64_t x) {
    if (x <= 0) return 0;
    return exact_isqrt(x - 1) + 1;
}

// Overflow-free exact floor((a + b) / 2) matching Python `(a + b) // 2` for all signed int64_t
inline int64_t floor_midpoint(int64_t lo, int64_t hi) {
    const i128 sum = static_cast<i128>(lo) + static_cast<i128>(hi);
    return static_cast<int64_t>((sum >= 0) ? (sum / 2) : ((sum - 1) / 2));
}

inline Seg narrow_axis_exact(const Seg& interval, const Seg& other,
                             int64_t min_o, int64_t max_o,
                             int64_t lo, int64_t hi) {
    int64_t a = interval.lo;
    int64_t b = interval.hi;
    int64_t c = other.lo;
    int64_t d = other.hi;
    i128 rem_hi_128 = sub128(static_cast<i128>(hi), mul128(min_o, min_o));
    if (rem_hi_128 < 0) {
        return Seg{1, 0};
    }
    int64_t upper = exact_ceil_isqrt(static_cast<int64_t>(rem_hi_128));
    int64_t u = (a >= c - upper) ? a : (c - upper);
    int64_t v = (b <= d + upper) ? b : (d + upper);
    i128 z_128 = sub128(static_cast<i128>(lo), mul128(max_o, max_o));
    if (z_128 > 0) {
        int64_t lower = exact_isqrt(static_cast<int64_t>(z_128));
        if (b - c < lower && d - lower < v) {
            v = d - lower;
        }
        if (d - a < lower && c + lower > u) {
            u = c + lower;
        }
    }
    return Seg{u, v};
}

// Returns true if non-empty (writing contracted boxes into `out`), false if pruned/empty.
inline bool propagate_exact(const BoxState& in, int64_t lo, int64_t hi, BoxState& out) {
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

                const int64_t nx = gap_seg(px, qx);
                const int64_t ny = gap_seg(py, qy);
                if (static_cast<i128>(nx) * nx + static_cast<i128>(ny) * ny > hi128) {
                    return false;
                }
                const int64_t fx = reach_seg(px, qx);
                const int64_t fy = reach_seg(py, qy);
                if (static_cast<i128>(fx) * fx + static_cast<i128>(fy) * fy < lo128) {
                    return false;
                }

                const Seg npx = narrow_axis_exact(px, qx, ny, fy, lo, hi);
                if (npx.lo > npx.hi) return false;
                const Seg npy = narrow_axis_exact(py, qy, nx, fx, lo, hi);
                if (npy.lo > npy.hi) return false;
                const Seg nqx = narrow_axis_exact(qx, px, ny, fy, lo, hi);
                if (nqx.lo > nqx.hi) return false;
                const Seg nqy = narrow_axis_exact(qy, py, nx, fx, lo, hi);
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
// Layer-1 Leaf Verifiers: Cone ("C"), Farkas ("F"), and Local Rigidity ("L")
// ---------------------------------------------------------------------------

inline void verify_cone_exact(const BoxState& st, int64_t a, int64_t hx, int64_t hy,
                              int64_t U, int64_t U2) {
    verify_check(st.pts[0].x.lo == 0 && st.pts[0].x.hi == 0 &&
                 st.pts[0].y.lo == 0 && st.pts[0].y.hi == 0 &&
                 st.pts[1].x.lo == U && st.pts[1].x.hi == U &&
                 st.pts[1].y.lo == 0 && st.pts[1].y.hi == 0,
                 "cone check: fixed diameter anchors violated");
    verify_check(a == 0 || a == 1, "cone check: invalid anchor index");
    verify_check(hx != 0 || hy != 0, "cone check: zero vector h");

    const int n = st.n;
    bool have_smax = false;
    i128 s_max = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            i128 dx_max = reach_seg(st.pts[i].x, st.pts[j].x);
            i128 dy_max = reach_seg(st.pts[i].y, st.pts[j].y);
            i128 d2 = add128(mul128(dx_max, dx_max), mul128(dy_max, dy_max));
            if (!have_smax || d2 < s_max) {
                s_max = d2;
                have_smax = true;
            }
        }
    }
    verify_check(have_smax, "cone check: empty pair set");

    const int64_t ax = (a == 0) ? 0 : U;
    const int64_t ay = 0;
    const Seg aseg_x{ax, ax};
    const Seg aseg_y{ay, ay};
    const i128 hx128 = hx;
    const i128 hy128 = hy;
    const i128 u2_128 = U2;

    for (int j = 0; j < n; ++j) {
        if (j == a) continue;
        const Seg& bx = st.pts[j].x;
        const Seg& by = st.pts[j].y;

        i128 dx_min = gap_seg(aseg_x, bx);
        i128 dy_min = gap_seg(aseg_y, by);
        if (add128(mul128(dx_min, dx_min), mul128(dy_min, dy_min)) <= s_max) {
            i128 x0 = mul128(sub128(static_cast<i128>(ax), static_cast<i128>(bx.lo)), hx128);
            i128 x1 = mul128(sub128(static_cast<i128>(ax), static_cast<i128>(bx.hi)), hx128);
            i128 y0 = mul128(sub128(static_cast<i128>(ay), static_cast<i128>(by.lo)), hy128);
            i128 y1 = mul128(sub128(static_cast<i128>(ay), static_cast<i128>(by.hi)), hy128);
            i128 min_dot = add128(x0 < x1 ? x0 : x1, y0 < y1 ? y0 : y1);
            verify_check(min_dot > 0, "cone unit separation failed");
        }

        i128 dx_max = reach_seg(aseg_x, bx);
        i128 dy_max = reach_seg(aseg_y, by);
        if (add128(mul128(dx_max, dx_max), mul128(dy_max, dy_max)) >= u2_128) {
            i128 x0 = mul128(sub128(static_cast<i128>(ax), static_cast<i128>(bx.lo)), hx128);
            i128 x1 = mul128(sub128(static_cast<i128>(ax), static_cast<i128>(bx.hi)), hx128);
            i128 y0 = mul128(sub128(static_cast<i128>(ay), static_cast<i128>(by.lo)), hy128);
            i128 y1 = mul128(sub128(static_cast<i128>(ay), static_cast<i128>(by.hi)), hy128);
            i128 max_dot = add128(x0 > x1 ? x0 : x1, y0 > y1 ? y0 : y1);
            verify_check(max_dot < 0, "cone diameter separation failed");
        }
    }
}

struct FarkasPair {
    int64_t code = 0;
    int64_t w = 0;
};

inline void verify_farkas_exact(const BoxState& st, const FarkasPair* pairs, size_t count,
                                int64_t lo, int64_t U2) {
    verify_check(count > 0, "empty Farkas certificate");
    const int n = st.n;
    std::array<std::array<i128, 2>, MAX_N> coef{};
    i128 rhs = 0;
    const i128 lo128 = lo;
    const i128 u2_128 = U2;

    for (size_t idx = 0; idx < count; ++idx) {
        const int64_t code = pairs[idx].code;
        const int64_t w = pairs[idx].w;
        verify_check(code >= 0 && w > 0, "Farkas multiplier non-positive or negative code");
        const int64_t edge_id = code / 2;
        const int64_t i = edge_id / n;
        const int64_t j = edge_id % n;
        verify_check(0 <= i && i < j && j < n, "Farkas edge indices out of range");
        const bool is_upper = (code % 2) != 0;
        const i128 w128 = w;

        if (is_upper) {
            rhs = add128(rhs, mul128(4 * w128, u2_128));
        } else {
            rhs = sub128(rhs, mul128(w128, lo128));
        }

        for (int d = 0; d < 2; ++d) {
            const Seg& pi = st.pts[i][d];
            const Seg& pj = st.pts[j][d];
            const i128 a = static_cast<i128>(pi.lo) - static_cast<i128>(pj.hi);
            const i128 b = static_cast<i128>(pi.hi) - static_cast<i128>(pj.lo);
            const i128 s = add128(a, b);
            i128 factor = 0;
            if (is_upper) {
                factor = mul128(4 * w128, s);
                rhs = add128(rhs, mul128(w128, mul128(s, s)));
            } else {
                factor = mul128(-w128, s);
                rhs = sub128(rhs, mul128(w128, mul128(a, b)));
            }
            coef[i][d] = add128(coef[i][d], factor);
            coef[j][d] = sub128(coef[j][d], factor);
        }
    }

    i128 minimum = 0;
    for (int i = 0; i < n; ++i) {
        for (int d = 0; d < 2; ++d) {
            const i128 c = coef[i][d];
            const int64_t endpt = (c >= 0) ? st.pts[i][d].lo : st.pts[i][d].hi;
            minimum = add128(minimum, mul128(c, static_cast<i128>(endpt)));
        }
    }
    verify_check(minimum > rhs, "nonseparating Farkas certificate (minimum <= rhs)");
}

struct LocalFrame {
    int anchor_a = 0;
    int anchor_b = 1;
    int n_core = 0;
    std::vector<std::array<int64_t, 2>> centers;
    int64_t radius = 0;
    int64_t weight_scale = 0;
    std::vector<std::vector<int64_t>> weights;
};

// Verify Huang n=9 "L" leaf: ["L", tag_int, slot_to_core_labels]
inline int verify_local_n9_exact(const BoxState& st, const std::vector<LocalFrame>& frames,
                                 int64_t tag, const int64_t* labels, size_t n_labels, int64_t U) {
    verify_check(st.n == 9 && n_labels == 9, "n=9 local label count mismatch");
    verify_check(frames.size() <= 1024, "n=9 local frame table too large");
    verify_check(tag >= 0 && tag < static_cast<int64_t>(4 * frames.size()), "n=9 local tag out of range");
    uint32_t seen_mask = 0;
    for (size_t k = 0; k < 9; ++k) {
        int64_t raw_v = labels[k];
        verify_check(0 <= raw_v && raw_v < 9, "n=9 local label out of range");
        int v = static_cast<int>(raw_v);
        seen_mask |= (1U << v);
    }
    verify_check(seen_mask == ((1U << 9) - 1U), "n=9 local labels not a permutation");

    const int f_idx = static_cast<int>(tag / 4);
    const int sx = static_cast<int>((tag / 2) % 2);
    const int sy = static_cast<int>(tag % 2);
    const LocalFrame& f = frames[static_cast<size_t>(f_idx)];
    const int64_t exp0 = sx ? f.anchor_b : f.anchor_a;
    const int64_t exp1 = sx ? f.anchor_a : f.anchor_b;
    verify_check(labels[0] == exp0 && labels[1] == exp1, "n=9 local anchor mismatch");

    for (int slot = 0; slot < 9; ++slot) {
        const int core_i = static_cast<int>(labels[static_cast<size_t>(slot)]);
        const int64_t cx = f.centers[static_cast<size_t>(core_i)][0];
        const int64_t cy = f.centers[static_cast<size_t>(core_i)][1];
        const int64_t tx = sx ? (U - cx) : cx;
        const int64_t ty = sy ? (-cy) : cy;
        const PtBox& p = st.pts[static_cast<size_t>(slot)];
        i128 err = std::max({
            abs128(sub128(static_cast<i128>(p.x.lo), static_cast<i128>(tx))),
            abs128(sub128(static_cast<i128>(p.x.hi), static_cast<i128>(tx))),
            abs128(sub128(static_cast<i128>(p.y.lo), static_cast<i128>(ty))),
            abs128(sub128(static_cast<i128>(p.y.hi), static_cast<i128>(ty)))
        });
        verify_check(add128(err, 1) <= static_cast<i128>(f.radius),
                     "n=9 local leaf outside rigid neighborhood");
    }
    return f_idx;
}

// Verify general/n=11 "L" leaf: ["L", [f_idx, sx, sy], core_to_slot_labels]
inline int verify_local_general_exact(const BoxState& st, const std::vector<LocalFrame>& frames,
                                      int64_t f_idx, int64_t sx, int64_t sy,
                                      const int64_t* core_to_slot, size_t n_core_labels, int64_t U) {
    verify_check(0 <= st.n && st.n <= MAX_N, "BoxState.n out of range");
    verify_check(frames.size() <= 1024, "local frame table too large");
    verify_check(f_idx >= 0 && f_idx < static_cast<int64_t>(frames.size()), "local f_idx out of range");
    verify_check((sx == 0 || sx == 1) && (sy == 0 || sy == 1), "local sx/sy invalid");
    const LocalFrame& f = frames[static_cast<size_t>(f_idx)];
    verify_check(0 <= f.n_core && f.n_core <= st.n &&
                 n_core_labels == static_cast<size_t>(f.n_core),
                 "local core_to_slot length mismatch");

    uint32_t used_slots = 0;
    for (int k = 0; k < f.n_core; ++k) {
        int64_t raw_slot = core_to_slot[static_cast<size_t>(k)];
        verify_check(0 <= raw_slot && raw_slot < st.n, "local slot out of range");
        int slot = static_cast<int>(raw_slot);
        verify_check((used_slots & (1U << slot)) == 0, "local core_to_slot not injective");
        used_slots |= (1U << slot);
    }

    const int64_t exp_a = sx ? 1 : 0;
    const int64_t exp_b = sx ? 0 : 1;
    verify_check(core_to_slot[static_cast<size_t>(f.anchor_a)] == exp_a &&
                 core_to_slot[static_cast<size_t>(f.anchor_b)] == exp_b,
                 "local frame anchor mapping mismatch");

    for (int core_k = 0; core_k < f.n_core; ++core_k) {
        const int slot = static_cast<int>(core_to_slot[static_cast<size_t>(core_k)]);
        const int64_t cx = f.centers[static_cast<size_t>(core_k)][0];
        const int64_t cy = f.centers[static_cast<size_t>(core_k)][1];
        const int64_t tx = sx ? (U - cx) : cx;
        const int64_t ty = sy ? (-cy) : cy;
        const PtBox& p = st.pts[static_cast<size_t>(slot)];
        i128 err = std::max({
            abs128(sub128(static_cast<i128>(p.x.lo), static_cast<i128>(tx))),
            abs128(sub128(static_cast<i128>(p.x.hi), static_cast<i128>(tx))),
            abs128(sub128(static_cast<i128>(p.y.lo), static_cast<i128>(ty))),
            abs128(sub128(static_cast<i128>(p.y.hi), static_cast<i128>(ty)))
        });
        verify_check(add128(err, 1) <= static_cast<i128>(f.radius),
                     "local leaf outside certified Lemma 3.1 neighborhood");
    }
    return static_cast<int>(f_idx);
}

// ---------------------------------------------------------------------------
// Pure-Integer Lemma 3.1 Frame Verifier + Full Core Algebra Verifiers (n=11, n=9)
// ---------------------------------------------------------------------------

inline std::vector<LocalFrame> parse_and_verify_lemma31_frames(
    const JsonArena& ja,
    uint32_t frames_arr_id,
    int n_core,
    const std::vector<std::pair<int, int>>& unit_edges,
    const std::vector<std::pair<int, int>>& diam_edges,
    const std::vector<std::pair<RatBox, RatBox>>* opt_cart_boxes,
    const RatBox* opt_z_box,
    int64_t U
) {
    const uint32_t n_frames = ja.arr_size(frames_arr_id);
    verify_check(n_frames == diam_edges.size(), "frame count != diam_edges count");
    std::vector<LocalFrame> out;
    out.reserve(n_frames);

    for (uint32_t fi = 0; fi < n_frames; ++fi) {
        uint32_t f_obj = ja.arr_elem(frames_arr_id, fi);
        uint32_t anc_id = ja.req_key(f_obj, "anchor");
        verify_check(ja.arr_size(anc_id) == 2, "frame anchor length != 2");
        int64_t a64 = ja.as_int64(ja.arr_elem(anc_id, 0));
        int64_t b64 = ja.as_int64(ja.arr_elem(anc_id, 1));
        verify_check(0 <= a64 && a64 < n_core && 0 <= b64 && b64 < n_core,
                     "frame anchor index out of range");
        int a = static_cast<int>(a64);
        int b = static_cast<int>(b64);
        verify_check(std::make_pair(a, b) == diam_edges[fi], "frame anchor mismatch vs diam_edges");

        uint32_t c_arr = ja.req_key(f_obj, "centers");
        verify_check(ja.arr_size(c_arr) == static_cast<uint32_t>(n_core), "frame centers count mismatch");

        LocalFrame lf;
        lf.anchor_a = a;
        lf.anchor_b = b;
        lf.n_core = n_core;
        lf.centers.resize(n_core);
        for (int i = 0; i < n_core; ++i) {
            uint32_t ci = ja.arr_elem(c_arr, i);
            verify_check(ja.arr_size(ci) == 2, "center dim != 2");
            lf.centers[i][0] = ja.as_int64(ja.arr_elem(ci, 0));
            lf.centers[i][1] = ja.as_int64(ja.arr_elem(ci, 1));
            verify_check(-4 * U <= lf.centers[i][0] && lf.centers[i][0] <= 4 * U &&
                         -4 * U <= lf.centers[i][1] && lf.centers[i][1] <= 4 * U,
                         "frame center coordinate out of grid bounds");
        }
        verify_check(lf.centers[a][0] == 0 && lf.centers[a][1] == 0 &&
                     lf.centers[b][0] == U && lf.centers[b][1] == 0,
                     "frame anchor endpoints != (0,0), (U,0)");

        if (opt_cart_boxes != nullptr && opt_z_box != nullptr) {
            const auto& cb = *opt_cart_boxes;
            const RatBox& zb = *opt_z_box;
            RatBox vx = cb[b].first - cb[a].first;
            RatBox vy = cb[b].second - cb[a].second;
            RatBox u_box{BigRat(U)};
            for (int i = 0; i < n_core; ++i) {
                RatBox dx = cb[i].first - cb[a].first;
                RatBox dy = cb[i].second - cb[a].second;
                RatBox nx = ((dx * vx + dy * vy) / zb) * u_box;
                RatBox ny = ((dy * vx - dx * vy) / zb) * u_box;
                verify_check(nx.inside(BigRat(BigInt(lf.centers[i][0]) - BigInt(1), BigUInt(1)),
                                       BigRat(BigInt(lf.centers[i][0]) + BigInt(1), BigUInt(1))),
                             "frame x center out of +-1 exact enclosure");
                verify_check(ny.inside(BigRat(BigInt(lf.centers[i][1]) - BigInt(1), BigUInt(1)),
                                       BigRat(BigInt(lf.centers[i][1]) + BigInt(1), BigUInt(1))),
                             "frame y center out of +-1 exact enclosure");
            }
        }

        lf.radius = ja.as_int64(ja.req_key(f_obj, "radius"));
        lf.weight_scale = ja.as_int64(ja.req_key(f_obj, "weight_scale"));
        verify_check(lf.radius > 1 && lf.radius <= U && lf.weight_scale > 0,
                     "invalid radius or weight_scale");

        std::vector<int> moving;
        for (int j = 0; j < n_core; ++j) {
            if (j != a && j != b) moving.push_back(j);
        }
        struct SignedEdge { int i, j, sgn; };
        std::vector<SignedEdge> edges;
        for (auto [ei, ej] : unit_edges) edges.push_back({ei, ej, -1});
        for (auto [ei, ej] : diam_edges) {
            if (!(ei == a && ej == b)) edges.push_back({ei, ej, 1});
        }

        const int dim = 2 * static_cast<int>(moving.size());
        uint32_t w_arr = ja.req_key(f_obj, "weights");
        verify_check(ja.arr_size(w_arr) == static_cast<uint32_t>(2 * dim), "frame weights row count mismatch");
        lf.weights.resize(2 * dim);

        const i128 u_unit = mul128(static_cast<i128>(U), static_cast<i128>(lf.weight_scale));
        for (int k = 0; k < 2 * dim; ++k) {
            uint32_t wk_id = ja.arr_elem(w_arr, k);
            verify_check(ja.arr_size(wk_id) == edges.size(), "frame weight vector len != active edges");
            lf.weights[k].resize(edges.size());
            i128 sw = 0;
            for (size_t e = 0; e < edges.size(); ++e) {
                int64_t wv = ja.as_int64(ja.arr_elem(wk_id, static_cast<uint32_t>(e)));
                verify_check(wv >= 0, "negative local multiplier");
                lf.weights[k][e] = wv;
                sw = add128(sw, static_cast<i128>(wv));
            }
            i128 residual = 0;
            for (int col = 0; col < dim; ++col) {
                int pt = moving[col / 2];
                int d_ax = col % 2;
                i128 total = 0;
                for (size_t e = 0; e < edges.size(); ++e) {
                    const auto& ed = edges[e];
                    if (pt == ed.i || pt == ed.j) {
                        int other = ed.i + ed.j - pt;
                        i128 delta = static_cast<i128>(lf.centers[pt][d_ax]) -
                                     static_cast<i128>(lf.centers[other][d_ax]);
                        total = add128(total, mul128(static_cast<i128>(lf.weights[k][e]) * ed.sgn * 2, delta));
                    }
                }
                i128 target = (col == k / 2) ? ((k % 2 == 0) ? 1 : -1) : 0;
                residual = add128(residual, abs128(sub128(total, mul128(u_unit, target))));
            }
            i128 err_budget = mul128(static_cast<i128>(16) + mul128(8, static_cast<i128>(lf.radius)), sw);
            verify_check(add128(residual, err_budget) < u_unit,
                         "Lemma 3.1 pure-integer separation radius check failed");
        }
        out.push_back(std::move(lf));
    }
    return out;
}

struct N11CoreVerified {
    int64_t L11 = 0;
    RatBox z_box;
    RatBox D_box;
    std::vector<std::pair<RatBox, RatBox>> cart_boxes;
    std::vector<std::pair<int, int>> unit_edges;
    std::vector<std::pair<int, int>> diam_edges;
    std::vector<LocalFrame> frames;
};

inline N11CoreVerified verify_n11_core_and_frames(const JsonArena& ja, uint32_t root_obj, int64_t U) {
    verify_check(ja.as_str(ja.req_key(root_obj, "schema")) == "erdos103_n11_exact_certificate_v1",
                 "n=11 certificate schema mismatch");
    uint32_t core = ja.req_key(root_obj, "core_algebra");
    uint32_t p_arr = ja.req_key(core, "polynomial_lo_to_hi");
    verify_check(ja.arr_size(p_arr) == 5, "P_11 length != 5");
    std::vector<int64_t> p_int(5);
    for (uint32_t i = 0; i < 5; ++i) p_int[i] = ja.as_int64(ja.arr_elem(p_arr, i));
    const std::vector<int64_t> expected_p11 = {19, -6, 132, -90, 9};
    verify_check(p_int == expected_p11, "P_11 polynomial coefficients mismatch");
    check_quartic_irreducible_mod5(p_int);

    uint32_t zb_arr = ja.req_key(core, "z_bracket");
    verify_check(ja.arr_size(zb_arr) == 2, "z_bracket len != 2");
    BigRat z_lo = BigRat::from_str(ja.as_str(ja.arr_elem(zb_arr, 0)));
    BigRat z_hi = BigRat::from_str(ja.as_str(ja.arr_elem(zb_arr, 1)));
    BigRat max_w(BigInt(1), BigUInt::pow10(60));
    verify_check(z_lo < z_hi && (z_hi - z_lo) <= max_w, "z_bracket width check failed");
    BigRat w_lo(822, 100);
    BigRat w_hi(823, 100);
    verify_check(w_lo < z_lo && z_hi < w_hi, "z_bracket outside (8.22, 8.23)");

    RatPoly p_r;
    for (int64_t c : p_int) p_r.emplace_back(c);
    verify_check((poly_eval_rat(p_r, z_lo) * poly_eval_rat(p_r, z_hi)).sign() < 0,
                 "P_11 lacks sign change on z_bracket");
    verify_check(sturm_variations(p_int, z_lo) - sturm_variations(p_int, z_hi) == 1,
                 "Sturm root count != 1 on z_bracket");
    verify_check(sturm_variations(p_int, w_lo) - sturm_variations(p_int, w_hi) == 1,
                 "Sturm root count != 1 on (8.22, 8.23)");

    RatBox z_box(z_lo, z_hi);
    RatBox D_box = z_box.sqrt_outward();
    uint32_t d30_arr = ja.req_key(core, "D_digits_30");
    verify_check(ja.arr_size(d30_arr) == 2, "D_digits_30 len != 2");
    BigUInt ten30 = BigUInt::pow10(30);
    BigRat d30_lo(ja.as_bigint(ja.arr_elem(d30_arr, 0)), ten30);
    BigRat d30_hi(ja.as_bigint(ja.arr_elem(d30_arr, 1)), ten30);
    verify_check(D_box.inside(d30_lo, d30_hi), "30-digit D_11* enclosure failed");

    int64_t L11 = ja.as_int64(ja.req_key(core, "L_11"));
    verify_check(L11 > 0 && L11 < INT64_MAX, "L_11 out of valid positive range");
    BigRat u2_rat(U * U);
    verify_check(BigRat(L11) * z_hi <= u2_rat && BigRat(L11 + 1) * z_lo > u2_rat,
                 "exact L_11 = floor(U^2 / z_11*) inequality failed");

    // Verify all 45 core pairs in Q[z]/(P_11(z))
    uint32_t eisen_arr = ja.req_key(core, "core_eisenstein_polys");
    verify_check(ja.arr_size(eisen_arr) == 10, "expected 10 core points");
    std::vector<std::pair<RatPoly, RatPoly>> eisen(10);
    for (uint32_t i = 0; i < 10; ++i) {
        uint32_t pt = ja.arr_elem(eisen_arr, i);
        verify_check(ja.arr_size(pt) == 2, "eisenstein pair len != 2");
        uint32_t up = ja.arr_elem(pt, 0);
        uint32_t vp = ja.arr_elem(pt, 1);
        for (uint32_t k = 0; k < ja.arr_size(up); ++k) {
            eisen[i].first.push_back(BigRat::from_str(ja.as_str(ja.arr_elem(up, k))));
        }
        for (uint32_t k = 0; k < ja.arr_size(vp); ++k) {
            eisen[i].second.push_back(BigRat::from_str(ja.as_str(ja.arr_elem(vp, k))));
        }
        poly_trim(eisen[i].first);
        poly_trim(eisen[i].second);
    }

    auto parse_edge_list = [&](uint32_t arr_id) {
        std::vector<std::pair<int, int>> res;
        for (uint32_t i = 0; i < ja.arr_size(arr_id); ++i) {
            uint32_t e = ja.arr_elem(arr_id, i);
            verify_check(ja.arr_size(e) == 2, "edge pair len != 2");
            int64_t u64 = ja.as_int64(ja.arr_elem(e, 0));
            int64_t v64 = ja.as_int64(ja.arr_elem(e, 1));
            verify_check(0 <= u64 && u64 < v64 && v64 < 10, "core edge index out of range");
            res.emplace_back(static_cast<int>(u64), static_cast<int>(v64));
        }
        return res;
    };
    auto unit_edges = parse_edge_list(ja.req_key(core, "unit_edges"));
    auto diam_edges = parse_edge_list(ja.req_key(core, "diam_edges"));
    verify_check(unit_edges.size() == 12 && diam_edges.size() == 6, "n=11 core edge counts != 12, 6");

    std::map<std::pair<int, int>, int> edge_kind;
    for (auto e : unit_edges) edge_kind[e] = 1;
    for (auto e : diam_edges) {
        verify_check(edge_kind.find(e) == edge_kind.end(), "overlapping unit and diam edges");
        edge_kind[e] = 2;
    }

    const RatPoly poly_one = {BigRat(1)};
    const RatPoly poly_z = {BigRat(0), BigRat(1)};
    for (int i = 0; i < 10; ++i) {
        for (int j = i + 1; j < 10; ++j) {
            RatPoly du = poly_add(eisen[i].first, eisen[j].first, -1);
            RatPoly dv = poly_add(eisen[i].second, eisen[j].second, -1);
            RatPoly dsq = poly_add(poly_add(poly_mul(du, du), poly_mul(du, dv), 1), poly_mul(dv, dv), 1);
            auto it = edge_kind.find({i, j});
            int k = (it == edge_kind.end()) ? 0 : it->second;
            if (k == 1) {
                verify_check(poly_rem(poly_add(dsq, poly_one, -1), p_r).empty(),
                             "unit edge not exact mod P_11");
            } else if (k == 2) {
                verify_check(poly_rem(poly_add(dsq, poly_z, -1), p_r).empty(),
                             "diam edge not exact mod P_11");
            } else {
                RatBox iv = poly_eval_box(dsq, z_box);
                verify_check(iv.lo > BigRat(1) && iv.hi < z_lo,
                             "inactive core pair not strictly inside (1, z_11*)");
            }
        }
    }

    RatBox sqrt3_box = RatBox(BigRat(3)).sqrt_outward();
    RatBox half_box(BigRat(1, 2));
    std::vector<std::pair<RatBox, RatBox>> cart_boxes;
    cart_boxes.reserve(10);
    for (int i = 0; i < 10; ++i) {
        RatBox u_iv = poly_eval_box(eisen[i].first, z_box);
        RatBox v_iv = poly_eval_box(eisen[i].second, z_box);
        cart_boxes.emplace_back(u_iv + v_iv * half_box, v_iv * sqrt3_box * half_box);
    }

    // Rattler disk clearance
    uint32_t rd = ja.req_key(core, "rattler_disk");
    uint32_t rc = ja.req_key(rd, "center_cartesian");
    verify_check(ja.arr_size(rc) == 2, "rattler center dim != 2");
    RatBox rx(BigRat::from_str(ja.as_str(ja.arr_elem(rc, 0))));
    RatBox ry(BigRat::from_str(ja.as_str(ja.arr_elem(rc, 1))));
    BigRat eps = BigRat::from_str(ja.as_str(ja.req_key(rd, "radius")));
    verify_check(eps > BigRat(0), "non-positive rattler radius");
    for (int i = 0; i < 10; ++i) {
        RatBox d_iv = ((rx - cart_boxes[i].first).square() + (ry - cart_boxes[i].second).square()).sqrt_outward();
        verify_check(d_iv.lo > BigRat(1) + eps, "rattler disk violates unit sep");
        verify_check(d_iv.hi < D_box.lo - eps, "rattler disk violates diam bound");
    }

    auto frames = parse_and_verify_lemma31_frames(
        ja, ja.req_key(root_obj, "local_frames"),
        10, unit_edges, diam_edges, &cart_boxes, &z_box, U
    );

    return N11CoreVerified{
        L11, std::move(z_box), std::move(D_box), std::move(cart_boxes),
        std::move(unit_edges), std::move(diam_edges), std::move(frames)
    };
}

inline void check_degree13_irreducible_mod17(const std::vector<int64_t>& poly, int64_t prime) {
    verify_check(prime == 17 && poly.size() == 14 && poly.back() == 1, "n=9 irreducibility header");
    auto modp = [](int64_t v) -> int {
        int r = static_cast<int>(v % 17);
        return r < 0 ? r + 17 : r;
    };
    auto trim_p = [](std::vector<int>& a) {
        while (!a.empty() && a.back() == 0) a.pop_back();
    };
    auto mul_p = [&](const std::vector<int>& a, const std::vector<int>& b) {
        if (a.empty() || b.empty()) return std::vector<int>{};
        std::vector<int> out(a.size() + b.size() - 1, 0);
        for (size_t i = 0; i < a.size(); ++i) {
            for (size_t j = 0; j < b.size(); ++j) {
                out[i + j] = (out[i + j] + a[i] * b[j]) % 17;
            }
        }
        trim_p(out);
        return out;
    };
    auto inv17 = [](int x) -> int {
        for (int y = 1; y < 17; ++y) {
            if ((x * y) % 17 == 1) return y;
        }
        throw VerifyError("inv17 zero");
    };
    auto rem_p = [&](std::vector<int> a, std::vector<int> b) {
        trim_p(a);
        trim_p(b);
        int inv = inv17(b.back());
        while (a.size() >= b.size()) {
            size_t off = a.size() - b.size();
            int c = (a.back() * inv) % 17;
            for (size_t i = 0; i < b.size(); ++i) {
                a[off + i] = (a[off + i] - c * b[i] % 17 + 17) % 17;
            }
            trim_p(a);
        }
        return a;
    };

    std::vector<int> p_mod(poly.size());
    for (size_t i = 0; i < poly.size(); ++i) p_mod[i] = modp(poly[i]);

    std::vector<int> x = {0, 1};
    std::vector<int> frob = x;
    for (int step = 0; step < 13; ++step) {
        std::vector<int> ans = {1};
        for (int k = 0; k < 17; ++k) {
            ans = rem_p(mul_p(ans, frob), p_mod);
        }
        frob = ans;
        if (step == 0) {
            std::vector<int> diff = ans;
            if (diff.size() < 2) diff.resize(2, 0);
            diff[1] = (diff[1] + 16) % 17;
            trim_p(diff);
            std::vector<int> ga = p_mod;
            std::vector<int> gb = rem_p(diff, p_mod);
            while (!gb.empty()) {
                auto nxt = rem_p(ga, gb);
                ga = std::move(gb);
                gb = std::move(nxt);
            }
            verify_check(ga.size() == 1, "n=9 polynomial has linear factor over F_17");
        }
    }
    verify_check(frob == x, "n=9 Frobenius x^(17^13)==x failed over F_17");
}

struct N9CoreVerified {
    int64_t L9 = 0;
    RatBox r_box;
    std::vector<std::pair<RatBox, RatBox>> cart_boxes;
    std::vector<std::pair<int, int>> short_edges;
    std::vector<std::pair<int, int>> far_edges;
    std::vector<LocalFrame> frames;
};

inline N9CoreVerified verify_n9_core_and_frames(const JsonArena& ja, uint32_t root_obj) {
    verify_check(ja.as_int64(ja.req_key(root_obj, "schema")) == 1, "ppl083 schema != 1");
    uint32_t nine = ja.req_key(root_obj, "nine");
    uint32_t p_arr = ja.req_key(nine, "polynomial");
    const std::vector<int64_t> exp9 = {
        1, -3, -8, 79, -181, -426, 2941, -5791, 5528, -2876, 795, -88, -4, 1
    };
    verify_check(ja.arr_size(p_arr) == exp9.size(), "n=9 poly size mismatch");
    std::vector<int64_t> p_int(exp9.size());
    RatPoly p_rat;
    for (uint32_t i = 0; i < exp9.size(); ++i) {
        p_int[i] = ja.as_int64(ja.arr_elem(p_arr, i));
        p_rat.emplace_back(p_int[i]);
    }
    verify_check(p_int == exp9, "n=9 polynomial mismatch");
    check_degree13_irreducible_mod17(p_int, ja.as_int64(ja.req_key(nine, "irreducible_prime")));

    uint32_t rt_arr = ja.req_key(nine, "root");
    verify_check(ja.arr_size(rt_arr) == 2, "n=9 root len != 2");
    BigRat r_lo = BigRat::from_str(ja.as_str(ja.arr_elem(rt_arr, 0)));
    BigRat r_hi = BigRat::from_str(ja.as_str(ja.arr_elem(rt_arr, 1)));
    BigRat out_lo(659, 100), out_hi(661, 100);
    verify_check(out_lo <= r_lo && r_lo < r_hi && r_hi <= out_hi, "n=9 root outside (6.59, 6.61)");
    verify_check((poly_eval_rat(p_rat, r_lo) * poly_eval_rat(p_rat, r_hi)).sign() < 0, "n=9 root sign");
    verify_check(sturm_variations(p_int, r_lo) - sturm_variations(p_int, r_hi) == 1, "n=9 Sturm root");
    verify_check(sturm_variations(p_int, out_lo) - sturm_variations(p_int, out_hi) == 1, "n=9 Sturm outer");

    RatBox r_box(r_lo, r_hi);
    BigUInt scale30 = BigUInt::pow10(30);
    uint32_t diam_arr = ja.req_key(nine, "diameter");
    verify_check(ja.arr_size(diam_arr) == 2, "n=9 diameter len != 2");
    BigRat dl(ja.as_bigint(ja.arr_elem(diam_arr, 0)), scale30);
    BigRat du(ja.as_bigint(ja.arr_elem(diam_arr, 1)), scale30);
    verify_check(dl > BigRat(0) && r_box.inside(dl * dl, du * du), "n=9 30-digit diameter enclosure");

    uint32_t coords_arr = ja.req_key(nine, "coordinates");
    verify_check(ja.arr_size(coords_arr) == 9, "n=9 coordinate count != 9");
    std::vector<std::pair<RatPoly, RatPoly>> polys9(9);
    RatBox sr = (RatBox(BigRat(4)) * r_box - RatBox(BigRat(1))).sqrt_outward();
    std::vector<std::pair<RatBox, RatBox>> cart;
    cart.reserve(9);
    for (uint32_t i = 0; i < 9; ++i) {
        uint32_t pt = ja.arr_elem(coords_arr, i);
        verify_check(ja.arr_size(pt) == 2, "n=9 point dim != 2");
        for (uint32_t d = 0; d < 2; ++d) {
            uint32_t pair_dn = ja.arr_elem(pt, d);
            verify_check(ja.arr_size(pair_dn) == 2, "n=9 rational poly pair len != 2");
            BigInt den_bi = ja.as_bigint(ja.arr_elem(pair_dn, 0));
            verify_check(den_bi.sign > 0, "n=9 coordinate denominator must be positive");
            BigUInt den = std::move(den_bi.mag);
            uint32_t nums = ja.arr_elem(pair_dn, 1);
            RatPoly rp;
            for (uint32_t k = 0; k < ja.arr_size(nums); ++k) {
                rp.emplace_back(ja.as_bigint(ja.arr_elem(nums, k)), den);
            }
            poly_trim(rp);
            if (d == 0) polys9[i].first = std::move(rp);
            else polys9[i].second = std::move(rp);
        }
        cart.emplace_back(poly_eval_box(polys9[i].first, r_box),
                          poly_eval_box(polys9[i].second, r_box) / sr);
    }

    const RatPoly s_poly = {BigRat(-1), BigRat(4)};
    const RatPoly z_poly = {BigRat(0), BigRat(1)};
    std::vector<std::pair<int, int>> short_e, far_e;
    for (int i = 0; i < 9; ++i) {
        for (int j = i + 1; j < 9; ++j) {
            RatPoly xp = poly_add(polys9[i].first, polys9[j].first, -1);
            RatPoly yp = poly_add(polys9[i].second, polys9[j].second, -1);
            RatPoly num = poly_add(poly_mul(s_poly, poly_mul(xp, xp)), poly_mul(yp, yp), 1);
            if (poly_rem(poly_add(num, s_poly, -1), p_rat).empty()) {
                short_e.emplace_back(i, j);
            } else if (poly_rem(poly_add(num, poly_mul(s_poly, z_poly), -1), p_rat).empty()) {
                far_e.emplace_back(i, j);
            } else {
                RatBox d = (cart[i].first - cart[j].first).square() +
                           (cart[i].second - cart[j].second).square();
                verify_check(BigRat(1) < d.lo && d.hi < r_lo, "n=9 middle pair not in (1, r)");
            }
        }
    }
    verify_check(short_e.size() == 11 && far_e.size() == 5, "n=9 edge inventory != (11, 5)");

    uint32_t gt = ja.req_key(root_obj, "global_tree");
    int64_t U = ja.as_int64(ja.req_key(gt, "grid"));
    int64_t lo = ja.as_int64(ja.req_key(gt, "lower_squared_grid"));
    verify_check(U == DEFAULT_U && lo > 0 && lo <= DEFAULT_U2, "n=9 grid or lower_squared_grid out of range");
    // Verify U * U // r.hi == lo
    BigUInt u2_num = BigUInt::mul(BigUInt(static_cast<uint64_t>(U) * static_cast<uint64_t>(U)), r_hi.den);
    BigUInt q_lo = BigUInt::divmod(u2_num, r_hi.num.mag).first;
    verify_check(q_lo == BigUInt(static_cast<uint64_t>(lo)) &&
                 static_cast<i128>(U) * static_cast<i128>(U) < 8 * static_cast<i128>(lo),
                 "n=9 safe lower cutoff check failed");

    auto frames = parse_and_verify_lemma31_frames(
        ja, ja.req_key(root_obj, "local_frames"),
        9, short_e, far_e, &cart, &r_box, U
    );

    return N9CoreVerified{
        lo, std::move(r_box), std::move(cart),
        std::move(short_e), std::move(far_e), std::move(frames)
    };
}

// ---------------------------------------------------------------------------
// Exact Canonical Root Enumerators (Huang n=9, Cert n=11, General V_4 Grid B)
// ---------------------------------------------------------------------------

struct GridEnumResult {
    int n = 0;
    int k_free = 0;
    int nx = 0;
    int ny = 0;
    int64_t U = 0;
    int64_t lo = 0;
    int64_t dx = 0;
    int64_t dy = 0;
    int64_t ymax_U = 0;
    int valid_cells = 0;
    int incompat_pairs = 0;
    int64_t total_cliques = 0;
    std::vector<PtBox> cells;
    std::vector<int> pool;
    std::vector<int> cid_to_pos;
    std::vector<BoxState> roots;
};

// Mode 0: Huang n=9 (`4x8`, ymax=U, ucnt >= 4 && rx >= ch)
// Mode 1: Cert n=11 (`4x8`, ymax=7/8 U, ucnt >= (k_free+1)/2 && rx >= ch)
// Mode 2: Exact V_4 = {e, r_x, r_y, r_{xy}} canonical Grid B (`4x8`, ymax=7/8 U, ch == min(orb))
inline GridEnumResult enumerate_canonical_roots(int n, int64_t U, int64_t lo, int mode) {
    const int k_free = n - 2;
    const int64_t U2 = U * U;
    const int nx = 4;
    const int ny = 8;
    int64_t dx = 0, dy = 0, ymax_U = 0;
    if (mode == 0) {
        verify_check(n == 9 && U % 4 == 0, "Huang n=9 grid U%4");
        dx = U / 4;
        dy = U / 4;
        ymax_U = U;
        verify_check(U2 < 8 * lo, "Huang n=9 distinct cell diagonal check");
    } else {
        verify_check(U % 32 == 0, "Grid B requires 32 | U");
        dx = U / 4;
        dy = (7 * U) / 32;
        ymax_U = (7 * U) / 8;
        verify_check(4 * mul128(ymax_U, ymax_U) > 3 * static_cast<i128>(U2), "Grid B height check");
        verify_check(mul128(dx, dx) + mul128(dy, dy) < static_cast<i128>(lo), "Grid B cell diag^2 < lo");
    }

    const PtBox end0{Seg{0, 0}, Seg{0, 0}};
    const PtBox end1{Seg{U, U}, Seg{0, 0}};

    std::vector<PtBox> cells;
    cells.reserve(nx * ny);
    for (int ix = 0; ix < nx; ++ix) {
        for (int iy = 0; iy < ny; ++iy) {
            cells.push_back(PtBox{
                Seg{ix * dx, (ix + 1) * dx},
                Seg{-ymax_U + iy * dy, -ymax_U + (iy + 1) * dy}
            });
        }
    }

    std::vector<int> pool;
    std::vector<int> cid_to_pos(nx * ny, -1);
    for (int cid = 0; cid < nx * ny; ++cid) {
        if (possible_box(cells[cid], end0, lo, U2) && possible_box(cells[cid], end1, lo, U2)) {
            cid_to_pos[cid] = static_cast<int>(pool.size());
            pool.push_back(cid);
        }
    }

    const int m = static_cast<int>(pool.size());
    verify_check(m <= 62, "pool size exceeds 64-bit bitmask");
    std::vector<uint64_t> compat(m, 0ULL);
    int incompat_pairs = 0;
    for (int a = 0; a < m; ++a) {
        for (int b = a + 1; b < m; ++b) {
            if (possible_box(cells[pool[a]], cells[pool[b]], lo, U2)) {
                compat[a] |= (1ULL << b);
                compat[b] |= (1ULL << a);
            } else {
                ++incompat_pairs;
            }
        }
    }

    const int half_y = ny / 2;
    const int need_upper = (k_free + 1) / 2;
    std::vector<int> is_upper(m, 0);
    std::vector<int> rx_pos(m, 0), ry_pos(m, 0), rxy_pos(m, 0);
    for (int a = 0; a < m; ++a) {
        int cid = pool[a];
        int ix = cid / ny;
        int iy = cid % ny;
        is_upper[a] = (iy >= half_y) ? 1 : 0;
        rx_pos[a] = cid_to_pos[ny * ((nx - 1) - ix) + iy];
        ry_pos[a] = cid_to_pos[ny * ix + ((ny - 1) - iy)];
        verify_check(rx_pos[a] >= 0 && ry_pos[a] >= 0, "Grid symmetry mapped outside valid pool");
    }
    for (int a = 0; a < m; ++a) {
        rxy_pos[a] = rx_pos[ry_pos[a]];
        verify_check(rx_pos[rx_pos[a]] == a && ry_pos[ry_pos[a]] == a &&
                     rx_pos[ry_pos[a]] == ry_pos[rx_pos[a]],
                     "V_4 involutions failed");
    }

    int64_t total_cliques = 0;
    int64_t orbit_1 = 0, orbit_2 = 0, orbit_4 = 0;
    std::vector<BoxState> roots;
    roots.reserve(80000);
    std::array<int, MAX_N> chosen{};

    auto lex_ge = [&](const std::array<int, MAX_N>& a, const std::array<int, MAX_N>& b) -> bool {
        for (int i = 0; i < k_free; ++i) {
            if (a[i] != b[i]) return a[i] > b[i];
        }
        return true;
    };
    auto lex_eq = [&](const std::array<int, MAX_N>& a, const std::array<int, MAX_N>& b) -> bool {
        for (int i = 0; i < k_free; ++i) {
            if (a[i] != b[i]) return false;
        }
        return true;
    };

    auto dfs = [&](auto& self, int depth, uint64_t avail, int ucnt) -> void {
        const int need = k_free - depth;
        if (depth == k_free) {
            ++total_cliques;
            if (mode == 0 || mode == 1) {
                if (ucnt >= need_upper) {
                    std::array<int, MAX_N> tx{};
                    for (int i = 0; i < k_free; ++i) tx[i] = rx_pos[chosen[i]];
                    std::sort(tx.begin(), tx.begin() + k_free);
                    if (lex_ge(tx, chosen)) {
                        BoxState st;
                        st.n = n;
                        st.pts[0] = end0;
                        st.pts[1] = end1;
                        for (int i = 0; i < k_free; ++i) {
                            st.pts[i + 2] = cells[pool[chosen[i]]];
                        }
                        roots.push_back(st);
                    }
                }
            } else {
                std::array<int, MAX_N> tx{}, ty{}, txy{};
                for (int i = 0; i < k_free; ++i) {
                    tx[i] = rx_pos[chosen[i]];
                    ty[i] = ry_pos[chosen[i]];
                    txy[i] = rxy_pos[chosen[i]];
                }
                std::sort(tx.begin(), tx.begin() + k_free);
                std::sort(ty.begin(), ty.begin() + k_free);
                std::sort(txy.begin(), txy.begin() + k_free);

                if (lex_ge(tx, chosen) && lex_ge(ty, chosen) && lex_ge(txy, chosen)) {
                    // Count distinct elements in orbit {chosen, tx, ty, txy} for Burnside check
                    int stab = 1;
                    if (lex_eq(tx, chosen)) ++stab;
                    if (lex_eq(ty, chosen)) ++stab;
                    if (lex_eq(txy, chosen)) ++stab;
                    int orb_sz = 4 / stab;
                    if (orb_sz == 1) ++orbit_1;
                    else if (orb_sz == 2) ++orbit_2;
                    else ++orbit_4;

                    BoxState st;
                    st.n = n;
                    st.pts[0] = end0;
                    st.pts[1] = end1;
                    for (int i = 0; i < k_free; ++i) {
                        st.pts[i + 2] = cells[pool[chosen[i]]];
                    }
                    roots.push_back(st);
                }
            }
            return;
        }

        uint64_t tmp = avail;
        while (tmp) {
            int v = __builtin_ctzll(tmp);
            tmp &= (tmp - 1ULL);
            uint64_t nxt = tmp & compat[v];
            if (__builtin_popcountll(nxt) >= need - 1) {
                chosen[depth] = v;
                self(self, depth + 1, nxt, ucnt + is_upper[v]);
            }
        }
    };

    dfs(dfs, 0, (1ULL << m) - 1ULL, 0);
    if (mode == 2) {
        verify_check(orbit_1 * 1 + orbit_2 * 2 + orbit_4 * 4 == total_cliques,
                     "Burnside V_4 orbit sum mismatch");
    }

    return GridEnumResult{
        n, k_free, nx, ny, U, lo, dx, dy, ymax_U, m, incompat_pairs, total_cliques,
        std::move(cells), std::move(pool), std::move(cid_to_pos), std::move(roots)
    };
}

// Compact canonical root table (~1.01 MiB for 75,790 n=11 roots instead of ~39.7 MiB BoxState vector)
struct CompactRootGrid {
    int n = 0;
    int k_free = 0;
    int64_t U = 0;
    PtBox end0{};
    PtBox end1{};
    std::vector<PtBox> pool_cells;
    std::vector<std::array<uint8_t, MAX_N - 2>> root_tuples;

    size_t size() const { return root_tuples.size(); }

    BoxState materialize(size_t r_idx) const {
        BoxState st;
        st.n = n;
        st.pts[0] = end0;
        st.pts[1] = end1;
        const auto& tup = root_tuples[r_idx];
        for (int i = 0; i < k_free; ++i) {
            st.pts[i + 2] = pool_cells[tup[static_cast<size_t>(i)]];
        }
        return st;
    }
};

inline CompactRootGrid enumerate_canonical_roots_compact(int n, int64_t U, int64_t lo, int mode) {
    verify_check(2 <= n && n <= MAX_N, "n out of range for CompactRootGrid");
    const int k_free = n - 2;
    const int64_t U2 = U * U;
    const int nx = 4;
    const int ny = 8;
    int64_t dx = 0, dy = 0, ymax_U = 0;
    if (mode == 0) {
        verify_check(n == 9 && U % 4 == 0, "Huang n=9 grid U%4");
        dx = U / 4;
        dy = U / 4;
        ymax_U = U;
        verify_check(U2 < 8 * lo, "Huang n=9 distinct cell diagonal check");
    } else {
        verify_check(U % 32 == 0, "Grid B requires 32 | U");
        dx = U / 4;
        dy = (7 * U) / 32;
        ymax_U = (7 * U) / 8;
        verify_check(4 * mul128(ymax_U, ymax_U) > 3 * static_cast<i128>(U2), "Grid B height check");
        verify_check(mul128(dx, dx) + mul128(dy, dy) < static_cast<i128>(lo), "Grid B cell diag^2 < lo");
    }

    const PtBox end0{Seg{0, 0}, Seg{0, 0}};
    const PtBox end1{Seg{U, U}, Seg{0, 0}};

    std::vector<PtBox> cells;
    cells.reserve(nx * ny);
    for (int ix = 0; ix < nx; ++ix) {
        for (int iy = 0; iy < ny; ++iy) {
            cells.push_back(PtBox{
                Seg{ix * dx, (ix + 1) * dx},
                Seg{-ymax_U + iy * dy, -ymax_U + (iy + 1) * dy}
            });
        }
    }

    std::vector<int> pool;
    std::vector<PtBox> pool_cells;
    std::vector<int> cid_to_pos(nx * ny, -1);
    for (int cid = 0; cid < nx * ny; ++cid) {
        if (possible_box(cells[cid], end0, lo, U2) && possible_box(cells[cid], end1, lo, U2)) {
            cid_to_pos[cid] = static_cast<int>(pool.size());
            pool.push_back(cid);
            pool_cells.push_back(cells[static_cast<size_t>(cid)]);
        }
    }

    const int m = static_cast<int>(pool.size());
    verify_check(m <= 62, "pool size exceeds 64-bit bitmask");
    std::vector<uint64_t> compat(static_cast<size_t>(m), 0ULL);
    for (int a = 0; a < m; ++a) {
        for (int b = a + 1; b < m; ++b) {
            if (possible_box(pool_cells[static_cast<size_t>(a)], pool_cells[static_cast<size_t>(b)], lo, U2)) {
                compat[static_cast<size_t>(a)] |= (1ULL << b);
                compat[static_cast<size_t>(b)] |= (1ULL << a);
            }
        }
    }

    const int half_y = ny / 2;
    const int need_upper = (k_free + 1) / 2;
    std::vector<int> is_upper(static_cast<size_t>(m), 0);
    std::vector<int> rx_pos(static_cast<size_t>(m), 0), ry_pos(static_cast<size_t>(m), 0), rxy_pos(static_cast<size_t>(m), 0);
    for (int a = 0; a < m; ++a) {
        int cid = pool[static_cast<size_t>(a)];
        int ix = cid / ny;
        int iy = cid % ny;
        is_upper[static_cast<size_t>(a)] = (iy >= half_y) ? 1 : 0;
        rx_pos[static_cast<size_t>(a)] = cid_to_pos[static_cast<size_t>(ny * ((nx - 1) - ix) + iy)];
        ry_pos[static_cast<size_t>(a)] = cid_to_pos[static_cast<size_t>(ny * ix + ((ny - 1) - iy))];
        verify_check(rx_pos[static_cast<size_t>(a)] >= 0 && ry_pos[static_cast<size_t>(a)] >= 0,
                     "Grid symmetry mapped outside valid pool");
    }
    for (int a = 0; a < m; ++a) {
        rxy_pos[static_cast<size_t>(a)] = rx_pos[static_cast<size_t>(ry_pos[static_cast<size_t>(a)])];
        verify_check(rx_pos[static_cast<size_t>(rx_pos[static_cast<size_t>(a)])] == a &&
                     ry_pos[static_cast<size_t>(ry_pos[static_cast<size_t>(a)])] == a &&
                     rx_pos[static_cast<size_t>(ry_pos[static_cast<size_t>(a)])] ==
                         ry_pos[static_cast<size_t>(rx_pos[static_cast<size_t>(a)])],
                     "V_4 involutions failed");
    }

    int64_t total_cliques = 0;
    int64_t orbit_1 = 0, orbit_2 = 0, orbit_4 = 0;
    std::vector<std::array<uint8_t, MAX_N - 2>> root_tuples;
    root_tuples.reserve(76000);
    std::array<int, MAX_N> chosen{};

    auto lex_ge = [&](const std::array<int, MAX_N>& a, const std::array<int, MAX_N>& b) -> bool {
        for (int i = 0; i < k_free; ++i) {
            if (a[static_cast<size_t>(i)] != b[static_cast<size_t>(i)]) {
                return a[static_cast<size_t>(i)] > b[static_cast<size_t>(i)];
            }
        }
        return true;
    };
    auto lex_eq = [&](const std::array<int, MAX_N>& a, const std::array<int, MAX_N>& b) -> bool {
        for (int i = 0; i < k_free; ++i) {
            if (a[static_cast<size_t>(i)] != b[static_cast<size_t>(i)]) return false;
        }
        return true;
    };

    auto push_tuple = [&]() {
        std::array<uint8_t, MAX_N - 2> tup{};
        for (int i = 0; i < k_free; ++i) {
            tup[static_cast<size_t>(i)] = static_cast<uint8_t>(chosen[static_cast<size_t>(i)]);
        }
        root_tuples.push_back(tup);
    };

    auto dfs = [&](auto& self, int depth, uint64_t avail, int ucnt) -> void {
        const int need = k_free - depth;
        if (depth == k_free) {
            ++total_cliques;
            if (mode == 0 || mode == 1) {
                if (ucnt >= need_upper) {
                    std::array<int, MAX_N> tx{};
                    for (int i = 0; i < k_free; ++i) {
                        tx[static_cast<size_t>(i)] = rx_pos[static_cast<size_t>(chosen[static_cast<size_t>(i)])];
                    }
                    std::sort(tx.begin(), tx.begin() + k_free);
                    if (lex_ge(tx, chosen)) push_tuple();
                }
            } else {
                std::array<int, MAX_N> tx{}, ty{}, txy{};
                for (int i = 0; i < k_free; ++i) {
                    size_t cv = static_cast<size_t>(chosen[static_cast<size_t>(i)]);
                    tx[static_cast<size_t>(i)] = rx_pos[cv];
                    ty[static_cast<size_t>(i)] = ry_pos[cv];
                    txy[static_cast<size_t>(i)] = rxy_pos[cv];
                }
                std::sort(tx.begin(), tx.begin() + k_free);
                std::sort(ty.begin(), ty.begin() + k_free);
                std::sort(txy.begin(), txy.begin() + k_free);
                if (lex_ge(tx, chosen) && lex_ge(ty, chosen) && lex_ge(txy, chosen)) {
                    int stab = 1;
                    if (lex_eq(tx, chosen)) ++stab;
                    if (lex_eq(ty, chosen)) ++stab;
                    if (lex_eq(txy, chosen)) ++stab;
                    int orb_sz = 4 / stab;
                    if (orb_sz == 1) ++orbit_1;
                    else if (orb_sz == 2) ++orbit_2;
                    else ++orbit_4;
                    push_tuple();
                }
            }
            return;
        }
        uint64_t tmp = avail;
        while (tmp) {
            int v = __builtin_ctzll(tmp);
            tmp &= (tmp - 1ULL);
            uint64_t nxt = tmp & compat[static_cast<size_t>(v)];
            if (__builtin_popcountll(nxt) >= need - 1) {
                chosen[static_cast<size_t>(depth)] = v;
                self(self, depth + 1, nxt, ucnt + is_upper[static_cast<size_t>(v)]);
            }
        }
    };

    dfs(dfs, 0, (1ULL << m) - 1ULL, 0);
    if (mode == 2) {
        verify_check(orbit_1 * 1 + orbit_2 * 2 + orbit_4 * 4 == total_cliques,
                     "Burnside V_4 orbit sum mismatch");
    }
    root_tuples.shrink_to_fit();

    return CompactRootGrid{
        n, k_free, U, end0, end1, std::move(pool_cells), std::move(root_tuples)
    };
}

}  // namespace p103
