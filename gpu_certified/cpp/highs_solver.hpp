#pragma once
/**
 * highs_solver.hpp — 18-core OpenMP C++20 B&B certificate generator, budgeted census,
 * and Knuth random-walk engine linked directly against native HiGHS (`Highs.h`).
 *
 * ZERO float trust: every Farkas LP dual ray / dual multiplier, every active-cone vector,
 * and every Lemma 3.1 local match is verified in 100% exact checked `__int128` arithmetic
 * before any node is closed.
 */

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <utility>
#include <vector>

#include "Highs.h"
#include "exact_kernel.hpp"

namespace p103 {

// ---------------------------------------------------------------------------
// Precomputed Orientation Templates for Lemma 3.1 Local Matching & Split Freeze
// ---------------------------------------------------------------------------

struct OrientationTpl {
    int f_idx = 0;
    int sx = 0;
    int sy = 0;
    int anchor_a = 0;
    int anchor_b = 1;
    int n_core = 0;
    int m_mov = 0;  // n_core - 2
    int64_t r_eff = 0;  // radius - 1
    std::array<int, MAX_N> mov_core_ids{};
    std::array<int64_t, MAX_N> cx{};
    std::array<int64_t, MAX_N> cy{};
};

inline std::vector<OrientationTpl> build_orientations(const std::vector<LocalFrame>& frames, int64_t U) {
    std::vector<OrientationTpl> out;
    out.reserve(frames.size() * 4);
    for (size_t fi = 0; fi < frames.size(); ++fi) {
        const LocalFrame& f = frames[fi];
        std::vector<int> mov;
        for (int k = 0; k < f.n_core; ++k) {
            if (k != f.anchor_a && k != f.anchor_b) mov.push_back(k);
        }
        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                OrientationTpl tpl;
                tpl.f_idx = static_cast<int>(fi);
                tpl.sx = sx;
                tpl.sy = sy;
                tpl.anchor_a = f.anchor_a;
                tpl.anchor_b = f.anchor_b;
                tpl.n_core = f.n_core;
                tpl.m_mov = static_cast<int>(mov.size());
                tpl.r_eff = f.radius - 1;
                for (int t = 0; t < tpl.m_mov; ++t) {
                    int ck = mov[t];
                    tpl.mov_core_ids[t] = ck;
                    tpl.cx[t] = sx ? (U - f.centers[ck][0]) : f.centers[ck][0];
                    tpl.cy[t] = sy ? (-f.centers[ck][1]) : f.centers[ck][1];
                }
                out.push_back(tpl);
            }
        }
    }
    return out;
}

struct LocalCert {
    int f_idx = 0;
    int sx = 0;
    int sy = 0;
    int n_core = 0;
    std::array<int64_t, MAX_N> core_to_slot{};
};

inline bool try_match_local(const BoxState& st,
                            const std::vector<LocalFrame>& frames,
                            const std::vector<OrientationTpl>& orients,
                            int64_t U,
                            LocalCert& out_cert) {
    if (orients.empty()) return false;
    const int n_mov_boxes = st.n - 2;
    for (const auto& tpl : orients) {
        const int m_tpl = tpl.m_mov;
        if (m_tpl > n_mov_boxes) continue;
        std::array<uint32_t, MAX_N> cand_masks{};
        bool possible = true;
        for (int t = 0; t < m_tpl; ++t) {
            const int64_t lox = tpl.cx[t] - tpl.r_eff;
            const int64_t hix = tpl.cx[t] + tpl.r_eff;
            const int64_t loy = tpl.cy[t] - tpl.r_eff;
            const int64_t hiy = tpl.cy[t] + tpl.r_eff;
            uint32_t mask = 0;
            for (int bi = 0; bi < n_mov_boxes; ++bi) {
                const PtBox& pb = st.pts[bi + 2];
                if (pb.x.lo >= lox && pb.x.hi <= hix && pb.y.lo >= loy && pb.y.hi <= hiy) {
                    mask |= (1U << bi);
                }
            }
            if (mask == 0) {
                possible = false;
                break;
            }
            cand_masks[t] = mask;
        }
        if (!possible) continue;

        std::array<int, MAX_N> assigned{};
        auto bt = [&](auto& self, int ti, uint32_t used) -> bool {
            if (ti == m_tpl) return true;
            uint32_t avail = cand_masks[ti] & ~used;
            while (avail) {
                int bi = __builtin_ctz(avail);
                avail &= (avail - 1U);
                assigned[ti] = bi;
                if (self(self, ti + 1, used | (1U << bi))) return true;
            }
            return false;
        };

        if (bt(bt, 0, 0U)) {
            out_cert.f_idx = tpl.f_idx;
            out_cert.sx = tpl.sx;
            out_cert.sy = tpl.sy;
            out_cert.n_core = tpl.n_core;
            out_cert.core_to_slot.fill(-1);
            out_cert.core_to_slot[tpl.anchor_a] = tpl.sx ? 1 : 0;
            out_cert.core_to_slot[tpl.anchor_b] = tpl.sx ? 0 : 1;
            for (int ti = 0; ti < m_tpl; ++ti) {
                out_cert.core_to_slot[tpl.mov_core_ids[ti]] = assigned[ti] + 2;
            }
            // Layer-1 exact integer verification
            verify_local_general_exact(st, frames, out_cert.f_idx, out_cert.sx, out_cert.sy,
                                       out_cert.core_to_slot.data(), out_cert.n_core, U);
            return true;
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// Exact Integer Anchor Active-Cone Pruning Generator (Zero Float Trust!)
// ---------------------------------------------------------------------------

struct ConeCert {
    int a = 0;
    int64_t hx = 0;
    int64_t hy = 0;
};

inline bool try_cone_prune(const BoxState& st, int64_t U, int64_t U2, ConeCert& out_cone) {
    const int n = st.n;
    bool have_smax = false;
    i128 s_max = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            i128 dx_max = reach_seg(st.pts[i].x, st.pts[j].x);
            i128 dy_max = reach_seg(st.pts[i].y, st.pts[j].y);
            i128 d2 = dx_max * dx_max + dy_max * dy_max;
            if (!have_smax || d2 < s_max) {
                s_max = d2;
                have_smax = true;
            }
        }
    }
    if (!have_smax) return false;

    constexpr double PI = 3.14159265358979323846264338327950288;
    std::array<double, 4 * MAX_N * 2> angles{};

    for (int a : {0, 1}) {
        const int64_t ax = (a == 0) ? 0 : U;
        const int64_t ay = 0;
        const Seg aseg_x{ax, ax};
        const Seg aseg_y{ay, ay};

        std::array<int, MAX_N> cand_u{};
        std::array<int, MAX_N> cand_d{};
        int nu = 0, nd = 0;
        for (int j = 0; j < n; ++j) {
            if (j == a) continue;
            i128 dx_min = gap_seg(aseg_x, st.pts[j].x);
            i128 dy_min = gap_seg(aseg_y, st.pts[j].y);
            if (dx_min * dx_min + dy_min * dy_min <= s_max) {
                cand_u[nu++] = j;
            }
            i128 dx_max = reach_seg(aseg_x, st.pts[j].x);
            i128 dy_max = reach_seg(aseg_y, st.pts[j].y);
            if (dx_max * dx_max + dy_max * dy_max >= static_cast<i128>(U2)) {
                cand_d[nd++] = j;
            }
        }

        int m_ang = 0;
        bool zero_vec = false;
        for (int ui = 0; ui < nu && !zero_vec; ++ui) {
            const PtBox& b = st.pts[cand_u[ui]];
            for (int64_t qx : {b.x.lo, b.x.hi}) {
                for (int64_t qy : {b.y.lo, b.y.hi}) {
                    int64_t vx = ax - qx;
                    int64_t vy = ay - qy;
                    if (vx == 0 && vy == 0) {
                        zero_vec = true;
                        break;
                    }
                    angles[m_ang++] = std::atan2(static_cast<double>(vy), static_cast<double>(vx));
                }
                if (zero_vec) break;
            }
        }
        if (zero_vec) continue;

        for (int di = 0; di < nd && !zero_vec; ++di) {
            const PtBox& b = st.pts[cand_d[di]];
            for (int64_t qx : {b.x.lo, b.x.hi}) {
                for (int64_t qy : {b.y.lo, b.y.hi}) {
                    int64_t vx = qx - ax;
                    int64_t vy = qy - ay;
                    if (vx == 0 && vy == 0) {
                        zero_vec = true;
                        break;
                    }
                    angles[m_ang++] = std::atan2(static_cast<double>(vy), static_cast<double>(vx));
                }
                if (zero_vec) break;
            }
        }
        if (zero_vec || m_ang == 0) continue;

        std::sort(angles.begin(), angles.begin() + m_ang);
        double best_gap = -1.0;
        double best_mid = 0.0;
        for (int k = 0; k < m_ang; ++k) {
            double g = (k + 1 < m_ang) ? (angles[k + 1] - angles[k])
                                       : ((angles[0] + 2.0 * PI) - angles[k]);
            double mid = angles[k] + 0.5 * g;
            if (g > best_gap) {
                best_gap = g;
                best_mid = mid;
            }
        }
        if (best_gap <= PI + 1e-12) continue;

        double theta_h = best_mid + PI;
        int64_t hx = static_cast<int64_t>(std::llround(std::cos(theta_h) * 1000000.0));
        int64_t hy = static_cast<int64_t>(std::llround(std::sin(theta_h) * 1000000.0));
        if (hx == 0 && hy == 0) continue;

        // 100% Exact Checked __int128 Verification
        bool ok = true;
        const i128 hx128 = hx;
        const i128 hy128 = hy;
        for (int ui = 0; ui < nu; ++ui) {
            const PtBox& b = st.pts[cand_u[ui]];
            i128 x0 = mul128(static_cast<i128>(ax - b.x.lo), hx128);
            i128 x1 = mul128(static_cast<i128>(ax - b.x.hi), hx128);
            i128 y0 = mul128(static_cast<i128>(ay - b.y.lo), hy128);
            i128 y1 = mul128(static_cast<i128>(ay - b.y.hi), hy128);
            if (add128(x0 < x1 ? x0 : x1, y0 < y1 ? y0 : y1) <= 0) {
                ok = false;
                break;
            }
        }
        if (!ok) continue;
        for (int di = 0; di < nd; ++di) {
            const PtBox& b = st.pts[cand_d[di]];
            i128 x0 = mul128(static_cast<i128>(ax - b.x.lo), hx128);
            i128 x1 = mul128(static_cast<i128>(ax - b.x.hi), hx128);
            i128 y0 = mul128(static_cast<i128>(ay - b.y.lo), hy128);
            i128 y1 = mul128(static_cast<i128>(ay - b.y.hi), hy128);
            if (add128(x0 > x1 ? x0 : x1, y0 > y1 ? y0 : y1) >= 0) {
                ok = false;
                break;
            }
        }
        if (ok) {
            verify_cone_exact(st, a, hx, hy, U, U2);
            out_cone = ConeCert{a, hx, hy};
            return true;
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// Soundness-Neutral Split Selector (Core-Priority Rattler Freeze + Widest Axis)
// ---------------------------------------------------------------------------

struct SplitChoice {
    int64_t width = 0;
    int pt_idx = -1;
    int axis = -1;
};

inline SplitChoice choose_widest_python_order(const BoxState& st) {
    SplitChoice best{-1, -1, -1};
    for (int i = 0; i < st.n; ++i) {
        for (int k = 0; k < 2; ++k) {
            int64_t w = st.pts[i][k].hi - st.pts[i][k].lo;
            // Match Python `max((w, i, k))` tuple ordering identically!
            if (w > best.width ||
                (w == best.width && (i > best.pt_idx || (i == best.pt_idx && k > best.axis)))) {
                best = SplitChoice{w, i, k};
            }
        }
    }
    return best;
}

inline SplitChoice choose_split_box(const BoxState& st,
                                    const std::vector<OrientationTpl>& orients,
                                    bool enable_rattler_freeze) {
    if (enable_rattler_freeze && !orients.empty() && orients[0].n_core < st.n) {
        const int n_mov = st.n - 2;
        for (int64_t mult : {int64_t{1}, int64_t{9}}) {
            for (const auto& tpl : orients) {
                const int m_tpl = tpl.m_mov;
                const int64_t w_cap = mult * tpl.r_eff;
                std::array<uint32_t, MAX_N> cand_masks{};
                bool ok = true;
                for (int t = 0; t < m_tpl; ++t) {
                    const int64_t lox = tpl.cx[t] - w_cap;
                    const int64_t hix = tpl.cx[t] + w_cap;
                    const int64_t loy = tpl.cy[t] - w_cap;
                    const int64_t hiy = tpl.cy[t] + w_cap;
                    uint32_t mask = 0;
                    for (int bi = 0; bi < n_mov; ++bi) {
                        const PtBox& pb = st.pts[bi + 2];
                        if (pb.x.lo <= hix && pb.x.hi >= lox && pb.y.lo <= hiy && pb.y.hi >= loy) {
                            mask |= (1U << bi);
                        }
                    }
                    if (mask == 0) {
                        ok = false;
                        break;
                    }
                    cand_masks[t] = mask;
                }
                if (!ok) continue;

                std::array<int, MAX_N> assigned{};
                auto bt = [&](auto& self, int ti, uint32_t used) -> bool {
                    if (ti == m_tpl) return true;
                    uint32_t avail = cand_masks[ti] & ~used;
                    while (avail) {
                        int bi = __builtin_ctz(avail);
                        avail &= (avail - 1U);
                        assigned[ti] = bi;
                        if (self(self, ti + 1, used | (1U << bi))) return true;
                    }
                    return false;
                };

                if (bt(bt, 0, 0U)) {
                    SplitChoice best{0, -1, -1};
                    for (int ti = 0; ti < m_tpl; ++ti) {
                        int bi = assigned[ti];
                        const PtBox& pb = st.pts[bi + 2];
                        if (pb.x.lo < tpl.cx[ti] - tpl.r_eff || pb.x.hi > tpl.cx[ti] + tpl.r_eff) {
                            int64_t w = pb.x.hi - pb.x.lo;
                            if (w > best.width) best = SplitChoice{w, bi + 2, 0};
                        }
                        if (pb.y.lo < tpl.cy[ti] - tpl.r_eff || pb.y.hi > tpl.cy[ti] + tpl.r_eff) {
                            int64_t w = pb.y.hi - pb.y.lo;
                            if (w > best.width) best = SplitChoice{w, bi + 2, 1};
                        }
                    }
                    if (best.width > 1) return best;
                    for (int ti = 0; ti < m_tpl; ++ti) {
                        int bi = assigned[ti];
                        for (int ax : {0, 1}) {
                            int64_t w = st.pts[bi + 2][ax].hi - st.pts[bi + 2][ax].lo;
                            if (w > best.width) best = SplitChoice{w, bi + 2, ax};
                        }
                    }
                    if (best.width > 1) return best;
                }
            }
        }
    }
    return choose_widest_python_order(st);
}

// ---------------------------------------------------------------------------
// Thread-Local Native HiGHS Dual Simplex + Exact __int128 Farkas Solver
// ---------------------------------------------------------------------------

struct RawFarkasRow {
    int64_t code = 0;
    int i = 0;
    int j = 0;
    int is_up = 0;
    i128 cx = 0;
    i128 cy = 0;
    i128 rhs_r = 0;
    double span_d = 1.0;
    double rhs_norm = 0.0;
};

class HighsFarkasSolver {
public:
    Highs highs_feas;
    Highs highs_slack;

    // Preallocated scratch buffers (zero heap churn per LP node)
    std::vector<RawFarkasRow> rows;
    std::vector<double> col_cost;
    std::vector<double> col_lower;
    std::vector<double> col_upper;
    std::vector<double> row_lower;
    std::vector<double> row_upper;
    std::vector<HighsInt> a_start;
    std::vector<HighsInt> a_index;
    std::vector<double> a_value;
    std::vector<double> dual_ray;
    std::vector<double> alpha_buf;

    HighsFarkasSolver() {
        configure_instance(highs_feas);
        configure_instance(highs_slack);
        rows.reserve(256);
    }

    static void configure_instance(Highs& h) {
        h.setOptionValue("output_flag", false);
        h.setOptionValue("log_to_console", false);
        h.setOptionValue("threads", 1);
        h.setOptionValue("presolve", "off");
        h.setOptionValue("solver", "simplex");
        h.setOptionValue("simplex_strategy", 1);  // Dual simplex
        h.setOptionValue("primal_feasibility_tolerance", 1e-9);
        h.setOptionValue("dual_feasibility_tolerance", 1e-9);
    }

    bool round_and_verify(const BoxState& st, int64_t lo, int64_t U2,
                          const double* y_nonneg, size_t m_rows,
                          std::vector<FarkasPair>& out_cert) {
        alpha_buf.assign(m_rows, 0.0);
        double max_alpha = 0.0;
        for (size_t r = 0; r < m_rows; ++r) {
            double y = y_nonneg[r];
            if (y > 0.0) {
                double a = y / rows[r].span_d;
                alpha_buf[r] = a;
                if (a > max_alpha) max_alpha = a;
            }
        }
        if (!(max_alpha > 0.0) || !std::isfinite(max_alpha)) return false;

        for (double scale : {1e8, 1e10, 1e12}) {
            out_cert.clear();
            int64_t g_all = 0;
            for (size_t r = 0; r < m_rows; ++r) {
                if (alpha_buf[r] <= 0.0) continue;
                double scaled = (alpha_buf[r] / max_alpha) * scale;
                if (scaled < 0.5) continue;
                int64_t wi = static_cast<int64_t>(std::llround(scaled));
                if (wi <= 0) continue;
                out_cert.push_back(FarkasPair{rows[r].code, wi});
                g_all = (g_all == 0) ? wi : std::gcd(g_all, wi);
            }
            if (out_cert.empty()) continue;
            if (g_all > 1) {
                for (auto& fp : out_cert) fp.w /= g_all;
            }

            // Fast exact checked __int128 verification!
            std::array<std::array<i128, 2>, MAX_N> coef{};
            i128 rhs_tot = 0;
            for (const auto& fp : out_cert) {
                // Match exact verify_farkas_exact arithmetic identically
                const int64_t code = fp.code;
                const i128 w = fp.w;
                const int i = static_cast<int>((code / 2) / st.n);
                const int j = static_cast<int>((code / 2) % st.n);
                const bool is_up = (code % 2) != 0;
                if (is_up) {
                    rhs_tot = add128(rhs_tot, mul128(4 * w, static_cast<i128>(U2)));
                } else {
                    rhs_tot = sub128(rhs_tot, mul128(w, static_cast<i128>(lo)));
                }
                for (int d = 0; d < 2; ++d) {
                    i128 a = static_cast<i128>(st.pts[i][d].lo) - static_cast<i128>(st.pts[j][d].hi);
                    i128 b = static_cast<i128>(st.pts[i][d].hi) - static_cast<i128>(st.pts[j][d].lo);
                    i128 s = add128(a, b);
                    i128 factor = 0;
                    if (is_up) {
                        factor = mul128(4 * w, s);
                        rhs_tot = add128(rhs_tot, mul128(w, mul128(s, s)));
                    } else {
                        factor = mul128(-w, s);
                        rhs_tot = sub128(rhs_tot, mul128(w, mul128(a, b)));
                    }
                    coef[i][d] = add128(coef[i][d], factor);
                    coef[j][d] = sub128(coef[j][d], factor);
                }
            }
            i128 minimum = 0;
            for (int i = 0; i < st.n; ++i) {
                for (int d = 0; d < 2; ++d) {
                    i128 c = coef[i][d];
                    int64_t ep = (c >= 0) ? st.pts[i][d].lo : st.pts[i][d].hi;
                    minimum = add128(minimum, mul128(c, static_cast<i128>(ep)));
                }
            }
            if (minimum > rhs_tot) {
                verify_farkas_exact(st, out_cert.data(), out_cert.size(), lo, U2);
                return true;
            }
        }
        out_cert.clear();
        return false;
    }

    bool try_farkas(const BoxState& st, int64_t lo, int64_t U2,
                    std::vector<FarkasPair>& out_cert,
                    uint64_t& n_lp_infeas_attempts,
                    uint64_t& n_exact_int_verified) {
        const int n = st.n;
        std::array<int64_t, MAX_N> x0{}, y0{}, wx{}, wy{};
        std::array<int, 2 * MAX_N> var_col{};
        var_col.fill(-1);
        int num_active_cols = 0;

        for (int i = 0; i < n; ++i) {
            x0[i] = st.pts[i].x.lo;
            y0[i] = st.pts[i].y.lo;
            wx[i] = st.pts[i].x.hi - st.pts[i].x.lo;
            wy[i] = st.pts[i].y.hi - st.pts[i].y.lo;
            if (i >= 2) {
                if (wx[i] > 0) var_col[2 * (i - 2)] = num_active_cols++;
                if (wy[i] > 0) var_col[2 * (i - 2) + 1] = num_active_cols++;
            }
        }

        rows.clear();
        const i128 lo128 = lo;
        const i128 u2_128 = U2;

        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (i == 0 && j == 1) continue;
                const int64_t code_base = 2 * (n * i + j);
                const i128 ax = static_cast<i128>(st.pts[i].x.lo) - static_cast<i128>(st.pts[j].x.hi);
                const i128 bx = static_cast<i128>(st.pts[i].x.hi) - static_cast<i128>(st.pts[j].x.lo);
                const i128 ay = static_cast<i128>(st.pts[i].y.lo) - static_cast<i128>(st.pts[j].y.hi);
                const i128 by = static_cast<i128>(st.pts[i].y.hi) - static_cast<i128>(st.pts[j].y.lo);
                const i128 sx = ax + bx;
                const i128 sy = ay + by;

                // 1) Lower-bound row (even code): -sx*(xi-xj) - sy*(yi-yj) <= -(lo + ax*bx + ay*by)
                {
                    const i128 rhs_lo = -(lo128 + ax * bx + ay * by);
                    const i128 base_lo = -sx * (x0[i] - x0[j]) - sy * (y0[i] - y0[j]);
                    const i128 b_u = rhs_lo - base_lo;
                    i128 max_u = 0, min_u = 0;
                    if (i >= 2) {
                        if (-sx > 0) max_u += (-sx) * wx[i]; else min_u += (-sx) * wx[i];
                        if (-sy > 0) max_u += (-sy) * wy[i]; else min_u += (-sy) * wy[i];
                    }
                    if (j >= 2) {
                        if (sx > 0) max_u += sx * wx[j]; else min_u += sx * wx[j];
                        if (sy > 0) max_u += sy * wy[j]; else min_u += sy * wy[j];
                    }
                    if (min_u > b_u) {
                        out_cert = {FarkasPair{code_base, 1}};
                        verify_farkas_exact(st, out_cert.data(), 1, lo, U2);
                        return true;
                    }
                    const i128 span = max_u - min_u;
                    if (max_u >= b_u && span > 0) {
                        double sd = static_cast<double>(span);
                        rows.push_back(RawFarkasRow{
                            code_base, i, j, 0, -sx, -sy, rhs_lo, sd,
                            static_cast<double>(b_u) / sd
                        });
                    }
                }

                // 2) Upper-bound row (odd code): 4*sx*(xi-xj) + 4*sy*(yi-yj) <= 4*U2 + sx^2 + sy^2
                {
                    const i128 rhs_hi = 4 * u2_128 + sx * sx + sy * sy;
                    const i128 base_hi = 4 * sx * (x0[i] - x0[j]) + 4 * sy * (y0[i] - y0[j]);
                    const i128 b_u = rhs_hi - base_hi;
                    i128 max_u = 0, min_u = 0;
                    if (i >= 2) {
                        if (sx > 0) max_u += 4 * sx * wx[i]; else min_u += 4 * sx * wx[i];
                        if (sy > 0) max_u += 4 * sy * wy[i]; else min_u += 4 * sy * wy[i];
                    }
                    if (j >= 2) {
                        if (-sx > 0) max_u += (-4 * sx) * wx[j]; else min_u += (-4 * sx) * wx[j];
                        if (-sy > 0) max_u += (-4 * sy) * wy[j]; else min_u += (-4 * sy) * wy[j];
                    }
                    if (min_u > b_u) {
                        out_cert = {FarkasPair{code_base + 1, 1}};
                        verify_farkas_exact(st, out_cert.data(), 1, lo, U2);
                        return true;
                    }
                    const i128 span = max_u - min_u;
                    if (max_u >= b_u && span > 0) {
                        double sd = static_cast<double>(span);
                        rows.push_back(RawFarkasRow{
                            code_base + 1, i, j, 1, 4 * sx, 4 * sy, rhs_hi, sd,
                            static_cast<double>(b_u) / sd
                        });
                    }
                }
            }
        }

        if (rows.empty() || num_active_cols == 0) return false;

        const HighsInt m_rows = static_cast<HighsInt>(rows.size());
        const HighsInt n_cols = static_cast<HighsInt>(num_active_cols);

        // Build row-wise sparse matrix for direct feasibility dual simplex: M v <= rhs_norm, v in [0, 1]
        col_cost.assign(n_cols, 0.0);
        col_lower.assign(n_cols, 0.0);
        col_upper.assign(n_cols, 1.0);
        row_lower.assign(m_rows, -kHighsInf);
        row_upper.resize(m_rows);
        a_start.resize(m_rows + 1);
        a_index.clear();
        a_value.clear();
        a_index.reserve(m_rows * 4);
        a_value.reserve(m_rows * 4);

        for (HighsInt r = 0; r < m_rows; ++r) {
            const auto& rw = rows[r];
            row_upper[r] = rw.rhs_norm;
            a_start[r] = static_cast<HighsInt>(a_index.size());
            auto push_entry = [&](int pt, int ax, i128 coeff) {
                if (pt < 2) return;
                int c = var_col[2 * (pt - 2) + ax];
                if (c < 0) return;
                int64_t w_pt = (ax == 0) ? wx[pt] : wy[pt];
                double val = static_cast<double>(coeff * w_pt) / rw.span_d;
                if (val != 0.0) {
                    a_index.push_back(static_cast<HighsInt>(c));
                    a_value.push_back(val);
                }
            };
            push_entry(rw.i, 0, rw.cx);
            push_entry(rw.i, 1, rw.cy);
            push_entry(rw.j, 0, -rw.cx);
            push_entry(rw.j, 1, -rw.cy);
        }
        a_start[m_rows] = static_cast<HighsInt>(a_index.size());

        HighsStatus pst = highs_feas.passModel(
            n_cols, m_rows, static_cast<HighsInt>(a_index.size()),
            static_cast<HighsInt>(MatrixFormat::kRowwise),
            static_cast<HighsInt>(ObjSense::kMinimize), 0.0,
            col_cost.data(), col_lower.data(), col_upper.data(),
            row_lower.data(), row_upper.data(),
            a_start.data(), a_index.data(), a_value.data()
        );
        if (pst == HighsStatus::kError) return false;
        highs_feas.run();

        if (highs_feas.getModelStatus() != HighsModelStatus::kInfeasible) {
            return false;
        }

        // HiGHS dual simplex returned kInfeasible!
        ++n_lp_infeas_attempts;

        bool has_ray = false;
        dual_ray.assign(m_rows, 0.0);
        if (highs_feas.getDualRay(has_ray, dual_ray.data()) != HighsStatus::kError && has_ray) {
            for (HighsInt r = 0; r < m_rows; ++r) {
                dual_ray[r] = (dual_ray[r] < 0.0) ? (-dual_ray[r]) : 0.0;
            }
            if (round_and_verify(st, lo, U2, dual_ray.data(), static_cast<size_t>(m_rows), out_cert)) {
                ++n_exact_int_verified;
                return true;
            }
        }

        // Maximum-margin Chebyshev Phase-I fallback on the same infeasible LP:
        // min t  s.t.  M v - t <= rhs_norm,  v in [0, 1],  t >= 0
        const HighsInt n_cols_s = n_cols + 1;
        col_cost.push_back(1.0);
        col_lower.push_back(0.0);
        col_upper.push_back(kHighsInf);

        std::vector<HighsInt> s_start(m_rows + 1, 0);
        std::vector<HighsInt> s_index;
        std::vector<double> s_value;
        s_index.reserve(a_index.size() + m_rows);
        s_value.reserve(a_value.size() + m_rows);
        for (HighsInt r = 0; r < m_rows; ++r) {
            s_start[r] = static_cast<HighsInt>(s_index.size());
            for (HighsInt k = a_start[r]; k < a_start[r + 1]; ++k) {
                s_index.push_back(a_index[k]);
                s_value.push_back(a_value[k]);
            }
            s_index.push_back(n_cols);
            s_value.push_back(-1.0);
        }
        s_start[m_rows] = static_cast<HighsInt>(s_index.size());

        if (highs_slack.passModel(
                n_cols_s, m_rows, static_cast<HighsInt>(s_index.size()),
                static_cast<HighsInt>(MatrixFormat::kRowwise),
                static_cast<HighsInt>(ObjSense::kMinimize), 0.0,
                col_cost.data(), col_lower.data(), col_upper.data(),
                row_lower.data(), row_upper.data(),
                s_start.data(), s_index.data(), s_value.data()
            ) != HighsStatus::kError) {
            highs_slack.run();
            if (highs_slack.getModelStatus() == HighsModelStatus::kOptimal &&
                highs_slack.getObjectiveValue() > 0.0) {
                const auto& rd = highs_slack.getSolution().row_dual;
                if (static_cast<HighsInt>(rd.size()) == m_rows) {
                    for (HighsInt r = 0; r < m_rows; ++r) {
                        dual_ray[r] = (rd[r] < 0.0) ? (-rd[r]) : 0.0;
                    }
                    if (round_and_verify(st, lo, U2, dual_ray.data(), static_cast<size_t>(m_rows), out_cert)) {
                        ++n_exact_int_verified;
                        return true;
                    }
                }
            }
        }
        return false;
    }
};

// ---------------------------------------------------------------------------
// Compact In-Memory Proof Tree Arena (for Clock 1B Production & Independent Replay)
// ---------------------------------------------------------------------------

enum class CertOp : uint8_t {
    Interval = 0,
    Cone = 1,
    Farkas = 2,
    Local = 3,
    Split = 4,
};

struct CertNode {
    CertOp op = CertOp::Interval;
    uint8_t a_or_f = 0;    // Cone: anchor (0/1); Local: f_idx; Split: pt_idx
    uint8_t sx_or_ax = 0;  // Local: sx; Split: axis
    uint8_t sy = 0;        // Local: sy
    uint8_t n_core = 0;    // Local: n_core
    uint32_t sub0 = 0;     // Farkas: offset; Split: left_id
    uint32_t sub1 = 0;     // Farkas: count;  Split: right_id
    int64_t i0 = 0;        // Cone: hx; Split: cut
    int64_t i1 = 0;        // Cone: hy
    std::array<uint8_t, MAX_N> labels{};
};

struct ProofTreeArena {
    std::vector<CertNode> nodes;
    std::vector<FarkasPair> farkas_pool;
    uint32_t root_id = 0;
};

struct TreeCounts {
    uint64_t interval = 0;
    uint64_t cone = 0;
    uint64_t dual = 0;
    uint64_t local = 0;
    uint64_t split = 0;
    int max_depth = 0;

    uint64_t total_leaves() const { return interval + cone + dual + local; }

    void add(const TreeCounts& o) {
        interval += o.interval;
        cone += o.cone;
        dual += o.dual;
        local += o.local;
        split += o.split;
        if (o.max_depth > max_depth) max_depth = o.max_depth;
    }
};

// Exact full-tree B&B certificate builder for a single root
inline void build_cert_tree_for_root(
    const BoxState& root_box,
    int64_t lo,
    int64_t U,
    int64_t U2,
    const std::vector<LocalFrame>& frames,
    const std::vector<OrientationTpl>& orients,
    bool enable_cone,
    bool enable_rattler_freeze,
    HighsFarkasSolver& lp_solver,
    ProofTreeArena& arena,
    TreeCounts& counts,
    uint64_t& n_lp_infeas_attempts,
    uint64_t& n_exact_int_verified
) {
    arena.nodes.clear();
    arena.farkas_pool.clear();
    counts = TreeCounts{};
    std::vector<FarkasPair> fcert;

    auto visit = [&](auto& self, const BoxState& in_box, int depth) -> uint32_t {
        if (depth > counts.max_depth) counts.max_depth = depth;
        BoxState bs;
        if (!propagate_exact(in_box, lo, U2, bs)) {
            ++counts.interval;
            uint32_t id = static_cast<uint32_t>(arena.nodes.size());
            CertNode nd{};
            nd.op = CertOp::Interval;
            arena.nodes.push_back(nd);
            return id;
        }

        LocalCert lcert;
        if (try_match_local(bs, frames, orients, U, lcert)) {
            ++counts.local;
            uint32_t id = static_cast<uint32_t>(arena.nodes.size());
            CertNode nd{};
            nd.op = CertOp::Local;
            nd.a_or_f = static_cast<uint8_t>(lcert.f_idx);
            nd.sx_or_ax = static_cast<uint8_t>(lcert.sx);
            nd.sy = static_cast<uint8_t>(lcert.sy);
            nd.n_core = static_cast<uint8_t>(lcert.n_core);
            for (int k = 0; k < lcert.n_core; ++k) {
                nd.labels[k] = static_cast<uint8_t>(lcert.core_to_slot[k]);
            }
            arena.nodes.push_back(nd);
            return id;
        }

        ConeCert ccert;
        if (enable_cone && try_cone_prune(bs, U, U2, ccert)) {
            ++counts.cone;
            uint32_t id = static_cast<uint32_t>(arena.nodes.size());
            CertNode nd{};
            nd.op = CertOp::Cone;
            nd.a_or_f = static_cast<uint8_t>(ccert.a);
            nd.i0 = ccert.hx;
            nd.i1 = ccert.hy;
            arena.nodes.push_back(nd);
            return id;
        }

        if (lp_solver.try_farkas(bs, lo, U2, fcert, n_lp_infeas_attempts, n_exact_int_verified)) {
            ++counts.dual;
            uint32_t off = static_cast<uint32_t>(arena.farkas_pool.size());
            arena.farkas_pool.insert(arena.farkas_pool.end(), fcert.begin(), fcert.end());
            uint32_t id = static_cast<uint32_t>(arena.nodes.size());
            CertNode nd{};
            nd.op = CertOp::Farkas;
            nd.sub0 = off;
            nd.sub1 = static_cast<uint32_t>(fcert.size());
            arena.nodes.push_back(nd);
            return id;
        }

        SplitChoice sp = choose_split_box(bs, orients, enable_rattler_freeze);
        verify_check(sp.width > 1, "Unresolved unit box (w <= 1) during full-tree generation");
        int64_t lo_c = bs.pts[sp.pt_idx][sp.axis].lo;
        int64_t hi_c = bs.pts[sp.pt_idx][sp.axis].hi;
        int64_t cut = floor_midpoint(lo_c, hi_c);
        verify_check(lo_c < cut && cut < hi_c, "Invalid midpoint split");

        BoxState left_bs = bs;
        BoxState right_bs = bs;
        left_bs.pts[sp.pt_idx][sp.axis].hi = cut;
        right_bs.pts[sp.pt_idx][sp.axis].lo = cut;

        ++counts.split;
        uint32_t node_id = static_cast<uint32_t>(arena.nodes.size());
        arena.nodes.push_back(CertNode{});  // reserve slot before recursive pushes
        uint32_t lid = self(self, left_bs, depth + 1);
        uint32_t rid = self(self, right_bs, depth + 1);

        CertNode nd{};
        nd.op = CertOp::Split;
        nd.a_or_f = static_cast<uint8_t>(sp.pt_idx);
        nd.sx_or_ax = static_cast<uint8_t>(sp.axis);
        nd.i0 = cut;
        nd.sub0 = lid;
        nd.sub1 = rid;
        arena.nodes[node_id] = nd;
        return node_id;
    };

    arena.root_id = visit(visit, root_box, 0);
}

// Independent Layer-1 verifier for an in-memory `ProofTreeArena` (Clock 1B replay)
inline TreeCounts verify_arena_tree_for_root(
    const BoxState& root_box,
    const ProofTreeArena& arena,
    const std::vector<LocalFrame>& frames,
    int64_t lo,
    int64_t U,
    int64_t U2
) {
    verify_check(!arena.nodes.empty(), "empty ProofTreeArena");
    TreeCounts counts{};
    struct FrameItem {
        BoxState box;
        uint32_t node_id;
        int depth;
    };
    std::vector<FrameItem> stack;
    stack.reserve(128);
    stack.push_back(FrameItem{root_box, arena.root_id, 0});

    while (!stack.empty()) {
        FrameItem cur = stack.back();
        stack.pop_back();
        if (cur.depth > counts.max_depth) counts.max_depth = cur.depth;
        verify_check(cur.node_id < arena.nodes.size(), "arena node_id out of bounds");
        const CertNode& nd = arena.nodes[cur.node_id];

        BoxState pts;
        bool non_empty = propagate_exact(cur.box, lo, U2, pts);
        if (nd.op == CertOp::Interval) {
            verify_check(!non_empty, "Clock 1B replay: unexcluded interval leaf");
            ++counts.interval;
            continue;
        }
        verify_check(non_empty, "Clock 1B replay: nonempty op on empty box");

        if (nd.op == CertOp::Cone) {
            verify_cone_exact(pts, nd.a_or_f, nd.i0, nd.i1, U, U2);
            ++counts.cone;
        } else if (nd.op == CertOp::Farkas) {
            verify_check(nd.sub1 > 0 &&
                         static_cast<uint64_t>(nd.sub0) + static_cast<uint64_t>(nd.sub1) <= arena.farkas_pool.size(),
                         "Clock 1B replay: Farkas slice out of bounds");
            verify_farkas_exact(pts, arena.farkas_pool.data() + nd.sub0, nd.sub1, lo, U2);
            ++counts.dual;
        } else if (nd.op == CertOp::Local) {
            std::array<int64_t, MAX_N> c2s{};
            for (int k = 0; k < nd.n_core; ++k) c2s[k] = nd.labels[k];
            verify_local_general_exact(pts, frames, nd.a_or_f, nd.sx_or_ax, nd.sy,
                                       c2s.data(), nd.n_core, U);
            ++counts.local;
        } else if (nd.op == CertOp::Split) {
            int idx = nd.a_or_f;
            int axis = nd.sx_or_ax;
            int64_t cut = nd.i0;
            verify_check(2 <= idx && idx < pts.n && (axis == 0 || axis == 1),
                         "Clock 1B replay: invalid split header");
            int64_t lo_c = pts.pts[idx][axis].lo;
            int64_t hi_c = pts.pts[idx][axis].hi;
            verify_check(lo_c < cut && cut < hi_c, "Clock 1B replay: split cut outside interval");
            BoxState left_bs = pts;
            BoxState right_bs = pts;
            left_bs.pts[idx][axis].hi = cut;
            right_bs.pts[idx][axis].lo = cut;
            ++counts.split;
            stack.push_back(FrameItem{right_bs, nd.sub1, cur.depth + 1});
            stack.push_back(FrameItem{left_bs, nd.sub0, cur.depth + 1});
        } else {
            throw VerifyError("Clock 1B replay: unknown CertOp");
        }
    }
    return counts;
}

// ---------------------------------------------------------------------------
// Budgeted B_cap Census & SplitMix64 Knuth Random Walk Engine (for Probe 0.3)
// ---------------------------------------------------------------------------

struct BudgetedRootResult {
    int root_idx = 0;
    bool closed = false;
    bool hit_w1 = false;
    uint64_t leaves_or_lb = 0;
    TreeCounts counts{};
};

// Starts from `bs_post_d0` ALREADY known to survive depth 0 (requires splitting at d=0).
inline BudgetedRootResult solve_root_budgeted_post_d0(
    int root_idx,
    const BoxState& bs_post_d0,
    int64_t lo,
    int64_t U,
    int64_t U2,
    const std::vector<LocalFrame>& frames,
    const std::vector<OrientationTpl>& orients,
    uint64_t b_cap,
    bool enable_cone,
    bool enable_rattler_freeze,
    HighsFarkasSolver& lp_solver
) {
    BudgetedRootResult res{};
    res.root_idx = root_idx;
    std::vector<FarkasPair> fcert;
    uint64_t dummy_infeas = 0, dummy_ver = 0;

    SplitChoice sp0 = choose_split_box(bs_post_d0, orients, enable_rattler_freeze);
    if (sp0.width <= 1) {
        res.closed = false;
        res.hit_w1 = true;
        res.leaves_or_lb = 2;
        return res;
    }
    int64_t lo0 = bs_post_d0.pts[sp0.pt_idx][sp0.axis].lo;
    int64_t hi0 = bs_post_d0.pts[sp0.pt_idx][sp0.axis].hi;
    int64_t cut0 = floor_midpoint(lo0, hi0);
    BoxState left0 = bs_post_d0;
    BoxState right0 = bs_post_d0;
    left0.pts[sp0.pt_idx][sp0.axis].hi = cut0;
    right0.pts[sp0.pt_idx][sp0.axis].lo = cut0;

    struct StackItem {
        BoxState box;
        int depth;
    };
    std::vector<StackItem> stack;
    stack.reserve(512);
    stack.push_back(StackItem{right0, 1});
    stack.push_back(StackItem{left0, 1});
    res.counts.split = 1;
    res.counts.max_depth = 1;
    uint64_t leaves = 0;

    while (!stack.empty()) {
        if (leaves + stack.size() > b_cap) {
            res.closed = false;
            res.hit_w1 = false;
            res.leaves_or_lb = leaves + stack.size();
            return res;
        }
        StackItem cur = stack.back();
        stack.pop_back();
        if (cur.depth > res.counts.max_depth) res.counts.max_depth = cur.depth;

        BoxState bs;
        if (!propagate_exact(cur.box, lo, U2, bs)) {
            ++leaves;
            ++res.counts.interval;
            continue;
        }
        LocalCert lcert;
        if (try_match_local(bs, frames, orients, U, lcert)) {
            ++leaves;
            ++res.counts.local;
            continue;
        }
        ConeCert ccert;
        if (enable_cone && try_cone_prune(bs, U, U2, ccert)) {
            ++leaves;
            ++res.counts.cone;
            continue;
        }
        if (lp_solver.try_farkas(bs, lo, U2, fcert, dummy_infeas, dummy_ver)) {
            ++leaves;
            ++res.counts.dual;
            continue;
        }

        SplitChoice sp = choose_split_box(bs, orients, enable_rattler_freeze);
        if (sp.width <= 1) {
            res.closed = false;
            res.hit_w1 = true;
            res.leaves_or_lb = leaves + stack.size() + 1;
            return res;
        }
        int64_t lo_c = bs.pts[sp.pt_idx][sp.axis].lo;
        int64_t hi_c = bs.pts[sp.pt_idx][sp.axis].hi;
        int64_t cut = floor_midpoint(lo_c, hi_c);
        BoxState left_bs = bs;
        BoxState right_bs = bs;
        left_bs.pts[sp.pt_idx][sp.axis].hi = cut;
        right_bs.pts[sp.pt_idx][sp.axis].lo = cut;
        ++res.counts.split;
        stack.push_back(StackItem{right_bs, cur.depth + 1});
        stack.push_back(StackItem{left_bs, cur.depth + 1});
    }

    res.closed = true;
    res.hit_w1 = false;
    res.leaves_or_lb = leaves;
    return res;
}

struct SplitMix64 {
    uint64_t state;
    explicit SplitMix64(uint64_t seed) : state(seed) {
        next();
        next();
    }
    uint64_t next() {
        uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    int coin() { return static_cast<int>((next() >> 63) & 1ULL); }
};

enum class WalkStatus : uint8_t {
    Interval = 0,
    Local = 1,
    Cone = 2,
    Dual = 3,
    DepthCapped = 4,
    UnresolvedUnitBox = 5,
};

struct KnuthWalkResult {
    int walk_id = 0;
    int root_idx = 0;
    int depth = 0;
    WalkStatus status = WalkStatus::Interval;
};

inline KnuthWalkResult run_knuth_walk_post_d0(
    int walk_id,
    int root_idx,
    const BoxState& bs_post_d0,
    int64_t lo,
    int64_t U,
    int64_t U2,
    const std::vector<LocalFrame>& frames,
    const std::vector<OrientationTpl>& orients,
    int d_max,
    uint64_t base_seed,
    bool enable_cone,
    bool enable_rattler_freeze,
    HighsFarkasSolver& lp_solver
) {
    SplitMix64 rng(base_seed ^ (static_cast<uint64_t>(walk_id + 1) * 0x9E3779B97F4A7C15ULL));
    std::vector<FarkasPair> fcert;
    uint64_t dummy_infeas = 0, dummy_ver = 0;

    BoxState bs = bs_post_d0;
    int depth = 0;
    while (true) {
        if (depth > 0) {
            BoxState next_bs;
            if (!propagate_exact(bs, lo, U2, next_bs)) {
                return KnuthWalkResult{walk_id, root_idx, depth, WalkStatus::Interval};
            }
            bs = next_bs;
            LocalCert lcert;
            if (try_match_local(bs, frames, orients, U, lcert)) {
                return KnuthWalkResult{walk_id, root_idx, depth, WalkStatus::Local};
            }
            ConeCert ccert;
            if (enable_cone && try_cone_prune(bs, U, U2, ccert)) {
                return KnuthWalkResult{walk_id, root_idx, depth, WalkStatus::Cone};
            }
            if (lp_solver.try_farkas(bs, lo, U2, fcert, dummy_infeas, dummy_ver)) {
                return KnuthWalkResult{walk_id, root_idx, depth, WalkStatus::Dual};
            }
        }
        if (depth >= d_max) {
            return KnuthWalkResult{walk_id, root_idx, depth, WalkStatus::DepthCapped};
        }
        SplitChoice sp = choose_split_box(bs, orients, enable_rattler_freeze);
        if (sp.width <= 1) {
            return KnuthWalkResult{walk_id, root_idx, depth, WalkStatus::UnresolvedUnitBox};
        }
        int64_t lo_c = bs.pts[sp.pt_idx][sp.axis].lo;
        int64_t hi_c = bs.pts[sp.pt_idx][sp.axis].hi;
        int64_t cut = floor_midpoint(lo_c, hi_c);
        if (rng.coin() == 1) {
            bs.pts[sp.pt_idx][sp.axis].lo = cut;
        } else {
            bs.pts[sp.pt_idx][sp.axis].hi = cut;
        }
        ++depth;
    }
}

}  // namespace p103
