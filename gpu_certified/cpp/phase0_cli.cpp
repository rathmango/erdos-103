/**
 * phase0_cli.cpp — 18-core C++20 + OpenMP + Native HiGHS CLI for Phase 0:
 *   - `verify-cert`: Standalone Clock 1A immutable exact verifier (supports both
 *                    `erdos103_n11_exact_certificate_v1` `.json.gz` and Huang `n = 9`
 *                    `ppl083_results.json`, used for tamper suite T1..T10 & replay).
 *   - `probe02`:     Complete Benchmark 1 suite (Clock 1A 1t/18t on n=9 & n=11,
 *                    per-leaf-type microsecond profiling, 6 B_10*+rattler & 12 S*
 *                    non-exclusion stress descents, Top-500 n=11 Farkas recovery,
 *                    and Clock 1B 18-core fresh production + independent replay on
 *                    full n=9 and full n=11).
 *   - `probe03-d0`:  18-core exact V_4-canonical Grid B enumeration, Lemma 3.1 pure-int
 *                    frame verification, A_n* non-exclusion check, and 100% exact depth-0
 *                    partition for Probe 0.3 (n = 12, n = 10).
 *   - `probe03-run`: 18-core exact B_cap = 500 B&B census + 5,000 SplitMix64 Knuth
 *                    random walks (d_max = 60) across S_hard for Probe 0.3.
 */

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "exact_bigint.hpp"
#include "exact_kernel.hpp"
#include "highs_solver.hpp"
#include "json_arena.hpp"

namespace p103 {

using Clock = std::chrono::steady_clock;

inline double elapsed_sec(Clock::time_point t0, Clock::time_point t1) {
    return std::chrono::duration<double>(t1 - t0).count();
}

// ---------------------------------------------------------------------------
// JSON Tree Replay Verifier (Clock 1A) — Supports n=11 Cert & Huang n=9 Cert
// ---------------------------------------------------------------------------

struct ReplayStats {
    TreeCounts counts{};
    std::array<uint64_t, 16> local_by_frame{};
    std::vector<int> root_max_depth;
    std::vector<uint64_t> root_leaves;
    // Per-leaf-type nanoseconds (populated when profile_leaf_types == true)
    uint64_t ns_iv = 0;
    uint64_t ns_cone = 0;
    uint64_t ns_farkas = 0;
    uint64_t ns_local = 0;
};

inline ReplayStats replay_json_global_tree(
    const JsonArena& ja,
    uint32_t gt_obj,
    const std::vector<BoxState>& roots,
    const std::vector<LocalFrame>& frames,
    int64_t expected_lo,
    int64_t U,
    bool is_n9_schema,
    int n_threads,
    bool profile_leaf_types = false
) {
    const int64_t U2 = U * U;
    const size_t n_roots = roots.size();

    if (is_n9_schema) {
        verify_check(ja.as_int64(ja.req_key(gt_obj, "grid")) == U, "n=9 grid mismatch");
        verify_check(ja.as_int64(ja.req_key(gt_obj, "coarse")) == 4, "n=9 coarse != 4");
        verify_check(ja.as_int64(ja.req_key(gt_obj, "lower_squared_grid")) == expected_lo, "n=9 lo mismatch");
    } else {
        verify_check(ja.as_int64(ja.req_key(gt_obj, "n")) == 11 &&
                     ja.as_int64(ja.req_key(gt_obj, "grid_U")) == U &&
                     ja.as_int64(ja.req_key(gt_obj, "nx")) == 4 &&
                     ja.as_int64(ja.req_key(gt_obj, "ny")) == 8 &&
                     ja.as_int64(ja.req_key(gt_obj, "ymax_num")) == 7 &&
                     ja.as_int64(ja.req_key(gt_obj, "ymax_den")) == 8,
                     "n=11 Grid B header mismatch");
        verify_check(ja.as_int64(ja.req_key(gt_obj, "lower_squared_grid")) == expected_lo,
                     "n=11 tree L_11 != core L_11");
    }
    verify_check(static_cast<size_t>(ja.as_int64(ja.req_key(gt_obj, "roots"))) == n_roots,
                 "tree roots count mismatch");

    // Map nontrivial root index -> JSON node id, validating canonical integer keys strictly
    uint32_t nt_obj = ja.req_key(gt_obj, "nontrivial");
    const JNode& nt_nd = ja.at(nt_obj);
    verify_check(nt_nd.kind == JKind::Obj, "nontrivial must be JSON object");
    std::vector<uint32_t> root_json_node(n_roots, UINT32_MAX);
    std::vector<uint8_t> seen_key(n_roots, 0);

    for (uint32_t i = 0; i < nt_nd.len; ++i) {
        const JKV& kv = ja.obj_items[nt_nd.u.off + i];
        std::string_view ksv = ja.span_to_sv(kv.key_off, kv.key_len);
        verify_check(!ksv.empty(), "empty key in nontrivial");
        for (char ch : ksv) {
            verify_check(ch >= '0' && ch <= '9', "non-digit key in nontrivial");
        }
        verify_check(ksv.size() == 1 || ksv[0] != '0', "leading-zero non-canonical key in nontrivial");
        int64_t r_idx = 0;
        auto [ptr, ec] = std::from_chars(ksv.data(), ksv.data() + ksv.size(), r_idx);
        verify_check(ec == std::errc() && ptr == ksv.data() + ksv.size(), "unparseable key in nontrivial");
        verify_check(0 <= r_idx && static_cast<size_t>(r_idx) < n_roots, "extraneous root index in nontrivial");
        verify_check(!seen_key[static_cast<size_t>(r_idx)], "duplicate root key in nontrivial");
        seen_key[static_cast<size_t>(r_idx)] = 1;
        root_json_node[static_cast<size_t>(r_idx)] = kv.val_idx;
    }

    ReplayStats out{};
    out.root_max_depth.assign(n_roots, 0);
    out.root_leaves.assign(n_roots, 0);

    std::string first_err;
    bool had_err = false;

    #pragma omp parallel num_threads(n_threads)
    {
        TreeCounts loc_counts{};
        std::array<uint64_t, 16> loc_by_f{};
        uint64_t l_ns_iv = 0, l_ns_cone = 0, l_ns_fark = 0, l_ns_loc = 0;

        struct StackItem {
            BoxState box;
            uint32_t jnode;
            int depth;
        };
        std::vector<StackItem> stack;
        stack.reserve(128);
        std::vector<FarkasPair> fp_buf;
        fp_buf.reserve(64);

        #pragma omp for schedule(dynamic, 64)
        for (size_t r_idx = 0; r_idx < n_roots; ++r_idx) {
            if (had_err) continue;
            try {
                stack.clear();
                stack.push_back(StackItem{roots[r_idx], root_json_node[r_idx], 0});
                int r_max_d = 0;
                uint64_t r_leaves = 0;

                while (!stack.empty()) {
                    StackItem cur = stack.back();
                    stack.pop_back();
                    if (cur.depth > r_max_d) r_max_d = cur.depth;

                    Clock::time_point tp0{};
                    if (profile_leaf_types) tp0 = Clock::now();

                    BoxState pts;
                    bool non_empty = propagate_exact(cur.box, expected_lo, U2, pts);

                    bool is_zero_node = (cur.jnode == UINT32_MAX) ||
                                        (ja.is_strict_int64(cur.jnode) && ja.as_int64(cur.jnode) == 0);
                    if (is_zero_node) {
                        verify_check(!non_empty, "unexcluded interval leaf at root " + std::to_string(r_idx));
                        if (profile_leaf_types) {
                            l_ns_iv += std::chrono::duration_cast<std::chrono::nanoseconds>(
                                Clock::now() - tp0).count();
                        }
                        ++loc_counts.interval;
                        ++r_leaves;
                        continue;
                    }

                    verify_check(non_empty, "non-zero certificate node on empty interval box");
                    uint32_t len = ja.arr_size(cur.jnode);
                    verify_check(len >= 2, "malformed certificate node array");
                    uint32_t head_id = ja.arr_elem(cur.jnode, 0);

                    if (ja.at(head_id).kind == JKind::Str) {
                        std::string_view tag = ja.as_str(head_id);
                        if (tag == "C") {
                            verify_check(!is_n9_schema && len == 4, "malformed cone leaf");
                            int64_t a = ja.as_int64(ja.arr_elem(cur.jnode, 1));
                            int64_t hx = ja.as_int64(ja.arr_elem(cur.jnode, 2));
                            int64_t hy = ja.as_int64(ja.arr_elem(cur.jnode, 3));
                            verify_cone_exact(pts, a, hx, hy, U, U2);
                            if (profile_leaf_types) {
                                l_ns_cone += std::chrono::duration_cast<std::chrono::nanoseconds>(
                                    Clock::now() - tp0).count();
                            }
                            ++loc_counts.cone;
                            ++r_leaves;
                        } else if (tag == "F") {
                            verify_check(len == 2, "malformed Farkas leaf");
                            uint32_t list_id = ja.arr_elem(cur.jnode, 1);
                            uint32_t m_entries = ja.arr_size(list_id);
                            verify_check(m_entries > 0, "empty Farkas weight list");
                            fp_buf.resize(m_entries);
                            for (uint32_t e = 0; e < m_entries; ++e) {
                                uint32_t pair_id = ja.arr_elem(list_id, e);
                                verify_check(ja.arr_size(pair_id) == 2, "Farkas entry len != 2");
                                fp_buf[e].code = ja.as_int64(ja.arr_elem(pair_id, 0));
                                fp_buf[e].w = ja.as_int64(ja.arr_elem(pair_id, 1));
                            }
                            verify_farkas_exact(pts, fp_buf.data(), m_entries, expected_lo, U2);
                            if (profile_leaf_types) {
                                l_ns_fark += std::chrono::duration_cast<std::chrono::nanoseconds>(
                                    Clock::now() - tp0).count();
                            }
                            ++loc_counts.dual;
                            ++r_leaves;
                        } else if (tag == "L") {
                            verify_check(len == 3, "malformed local leaf");
                            int f_used = 0;
                            if (is_n9_schema) {
                                int64_t ltag = ja.as_int64(ja.arr_elem(cur.jnode, 1));
                                uint32_t lab_id = ja.arr_elem(cur.jnode, 2);
                                uint32_t n_lab = ja.arr_size(lab_id);
                                verify_check(n_lab == 9, "n=9 local labels len != 9");
                                std::array<int, 9> labs{};
                                for (uint32_t k = 0; k < 9; ++k) {
                                    labs[k] = static_cast<int>(ja.as_int64(ja.arr_elem(lab_id, k)));
                                }
                                f_used = verify_local_n9_exact(pts, frames, ltag, labs.data(), 9, U);
                            } else {
                                uint32_t meta_id = ja.arr_elem(cur.jnode, 1);
                                verify_check(ja.arr_size(meta_id) == 3, "local meta len != 3");
                                int64_t f_idx = ja.as_int64(ja.arr_elem(meta_id, 0));
                                int64_t sx = ja.as_int64(ja.arr_elem(meta_id, 1));
                                int64_t sy = ja.as_int64(ja.arr_elem(meta_id, 2));
                                uint32_t lab_id = ja.arr_elem(cur.jnode, 2);
                                uint32_t n_lab = ja.arr_size(lab_id);
                                verify_check(n_lab <= MAX_N, "local labels exceed MAX_N");
                                std::array<int, MAX_N> labs{};
                                for (uint32_t k = 0; k < n_lab; ++k) {
                                    labs[k] = static_cast<int>(ja.as_int64(ja.arr_elem(lab_id, k)));
                                }
                                f_used = verify_local_general_exact(pts, frames, f_idx, sx, sy,
                                                                    labs.data(), n_lab, U);
                            }
                            if (profile_leaf_types) {
                                l_ns_loc += std::chrono::duration_cast<std::chrono::nanoseconds>(
                                    Clock::now() - tp0).count();
                            }
                            ++loc_counts.local;
                            if (0 <= f_used && f_used < 16) ++loc_by_f[f_used];
                            ++r_leaves;
                        } else {
                            throw VerifyError("Unknown leaf tag: " + std::string(tag));
                        }
                    } else {
                        verify_check(len == 5, "malformed split node");
                        int64_t idx = ja.as_int64(head_id);
                        int64_t axis = ja.as_int64(ja.arr_elem(cur.jnode, 1));
                        int64_t cut = ja.as_int64(ja.arr_elem(cur.jnode, 2));
                        uint32_t left_nd = ja.arr_elem(cur.jnode, 3);
                        uint32_t right_nd = ja.arr_elem(cur.jnode, 4);
                        verify_check(2 <= idx && idx < pts.n && (axis == 0 || axis == 1),
                                     "invalid split header");
                        int64_t lo_c = pts.pts[idx][axis].lo;
                        int64_t hi_c = pts.pts[idx][axis].hi;
                        verify_check(lo_c < cut && cut < hi_c, "split cut outside box interval");
                        BoxState left_bs = pts;
                        BoxState right_bs = pts;
                        left_bs.pts[idx][axis].hi = cut;
                        right_bs.pts[idx][axis].lo = cut;
                        ++loc_counts.split;
                        stack.push_back(StackItem{right_bs, right_nd, cur.depth + 1});
                        stack.push_back(StackItem{left_bs, left_nd, cur.depth + 1});
                    }
                }
                if (r_max_d > loc_counts.max_depth) loc_counts.max_depth = r_max_d;
                out.root_max_depth[r_idx] = r_max_d;
                out.root_leaves[r_idx] = r_leaves;
            } catch (const std::exception& ex) {
                #pragma omp critical
                {
                    if (!had_err) {
                        had_err = true;
                        first_err = ex.what();
                    }
                }
            }
        }

        #pragma omp critical
        {
            out.counts.add(loc_counts);
            for (size_t f = 0; f < 16; ++f) out.local_by_frame[f] += loc_by_f[f];
            out.ns_iv += l_ns_iv;
            out.ns_cone += l_ns_cone;
            out.ns_farkas += l_ns_fark;
            out.ns_local += l_ns_loc;
        }
    }

    if (had_err) {
        throw VerifyError(first_err);
    }

    // Verify partition identity and exact header counts
    uint64_t total_leaves = out.counts.total_leaves();
    verify_check(total_leaves == n_roots + out.counts.split,
                 "tree partition identity leaves == roots + splits failed");
    verify_check(out.counts.max_depth == static_cast<int>(ja.as_int64(ja.req_key(gt_obj, "depth"))),
                 "tree max_depth mismatch vs header");

    uint32_t cnt_obj = ja.req_key(gt_obj, "counts");
    verify_check(static_cast<uint64_t>(ja.as_int64(ja.req_key(cnt_obj, "interval"))) == out.counts.interval &&
                 static_cast<uint64_t>(ja.as_int64(ja.req_key(cnt_obj, "dual"))) == out.counts.dual &&
                 static_cast<uint64_t>(ja.as_int64(ja.req_key(cnt_obj, "local"))) == out.counts.local &&
                 static_cast<uint64_t>(ja.as_int64(ja.req_key(cnt_obj, "split"))) == out.counts.split,
                 "tree counts mismatch vs header");
    if (!is_n9_schema) {
        verify_check(static_cast<uint64_t>(ja.as_int64(ja.req_key(cnt_obj, "cone"))) == out.counts.cone,
                     "tree cone count mismatch vs header");
        verify_check(static_cast<uint64_t>(ja.as_int64(ja.req_key(gt_obj, "total_leaves"))) == total_leaves,
                     "tree total_leaves mismatch vs header");
        int64_t nt_cnt_key = ja.find_key(gt_obj, "nontrivial_count");
        if (nt_cnt_key >= 0) {
            verify_check(static_cast<uint32_t>(ja.as_int64(static_cast<uint32_t>(nt_cnt_key))) == nt_nd.len,
                         "nontrivial_count mismatch");
        }
    }

    return out;
}

// ---------------------------------------------------------------------------
// Exact Closed-Interval Non-Exclusion Stress Descent Checker
// ---------------------------------------------------------------------------

// Converts an exact rational interval [q_lo, q_hi] (already scaled by U) into the tightest
// closed integer interval [floor(q_lo), ceil(q_hi)] so any integer grid box [bx0, bx1]
// containing the real point x* in [q_lo, q_hi] MUST intersect [floor(q_lo), ceil(q_hi)]!
inline Seg ratbox_to_outer_int_seg(const RatBox& rb) {
    auto floor_rat = [](const BigRat& q) -> int64_t {
        if (q.is_zero()) return 0;
        auto [quo, rem] = BigUInt::divmod(q.num.mag, q.den);
        int64_t mag64 = quo.is_zero() ? 0 : static_cast<int64_t>(quo.limbs[0]) |
                        (quo.limbs.size() > 1 ? (static_cast<int64_t>(quo.limbs[1]) << 32) : 0LL);
        if (q.num.sign > 0) return mag64;
        return rem.is_zero() ? (-mag64) : (-mag64 - 1);
    };
    auto ceil_rat = [&](const BigRat& q) -> int64_t {
        return -floor_rat(-q);
    };
    return Seg{floor_rat(rb.lo), ceil_rat(rb.hi)};
}

inline bool point_enclosure_matches_box(const std::vector<PtBox>& mov_pts, const BoxState& st) {
    const int m = static_cast<int>(mov_pts.size());
    verify_check(m == st.n - 2, "mov_pts size mismatch");
    std::array<uint32_t, MAX_N> cand{};
    for (int i = 0; i < m; ++i) {
        uint32_t mask = 0;
        for (int b = 0; b < m; ++b) {
            const PtBox& pb = st.pts[b + 2];
            if (!(mov_pts[i].x.hi < pb.x.lo || mov_pts[i].x.lo > pb.x.hi ||
                  mov_pts[i].y.hi < pb.y.lo || mov_pts[i].y.lo > pb.y.hi)) {
                mask |= (1U << b);
            }
        }
        if (mask == 0) return false;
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

struct StressWalkSummary {
    int total_canonical_walks = 0;
    int total_local_terminal_branches = 0;
    int false_exclusions = 0;
};

// Verify non-exclusion on an in-memory ProofTreeArena forest AND optional JSON tree
inline StressWalkSummary run_non_exclusion_stress_arena(
    const std::vector<std::pair<RatBox, RatBox>>& cart_pts,
    const RatBox& z_box,
    const std::vector<std::pair<int, int>>& diam_frames,
    int64_t U,
    int64_t lo,
    const std::vector<BoxState>& roots,
    const std::vector<ProofTreeArena>& arenas
) {
    const int n_pts = static_cast<int>(cart_pts.size());
    const int64_t U2 = U * U;
    const RatBox u_rb{BigRat(U)};
    const RatBox one_rb{BigRat(1)};

    StressWalkSummary sum{};

    for (size_t fi = 0; fi < diam_frames.size(); ++fi) {
        auto [a, b] = diam_frames[fi];
        RatBox vx = cart_pts[b].first - cart_pts[a].first;
        RatBox vy = cart_pts[b].second - cart_pts[a].second;
        std::vector<std::pair<RatBox, RatBox>> norm(n_pts);
        for (int i = 0; i < n_pts; ++i) {
            RatBox dx = cart_pts[i].first - cart_pts[a].first;
            RatBox dy = cart_pts[i].second - cart_pts[a].second;
            norm[i] = {(dx * vx + dy * vy) / z_box, (dy * vx - dx * vy) / z_box};
        }

        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                std::vector<PtBox> mov_pts;
                mov_pts.reserve(n_pts - 2);
                for (int i = 0; i < n_pts; ++i) {
                    if (i == a || i == b) continue;
                    RatBox xb = (sx ? (one_rb - norm[i].first) : norm[i].first) * u_rb;
                    RatBox yb = (sy ? (-norm[i].second) : norm[i].second) * u_rb;
                    mov_pts.push_back(PtBox{ratbox_to_outer_int_seg(xb), ratbox_to_outer_int_seg(yb)});
                }

                for (size_t r_idx = 0; r_idx < roots.size(); ++r_idx) {
                    if (!point_enclosure_matches_box(mov_pts, roots[r_idx])) continue;
                    ++sum.total_canonical_walks;

                    const ProofTreeArena& ar = arenas[r_idx];
                    struct Item { BoxState box; uint32_t nid; };
                    std::vector<Item> st_vec = {Item{roots[r_idx], ar.root_id}};
                    int walk_local_hits = 0;

                    while (!st_vec.empty()) {
                        Item cur = st_vec.back();
                        st_vec.pop_back();
                        BoxState pts;
                        bool ne = propagate_exact(cur.box, lo, U2, pts);
                        if (!ne || !point_enclosure_matches_box(mov_pts, pts)) {
                            // Propagate never eliminates a true feasible configuration!
                            ++sum.false_exclusions;
                            continue;
                        }
                        const CertNode& nd = ar.nodes[cur.nid];
                        if (nd.op == CertOp::Local) {
                            ++walk_local_hits;
                            ++sum.total_local_terminal_branches;
                        } else if (nd.op == CertOp::Split) {
                            BoxState lbs = pts;
                            BoxState rbs = pts;
                            lbs.pts[nd.a_or_f][nd.sx_or_ax].hi = nd.i0;
                            rbs.pts[nd.a_or_f][nd.sx_or_ax].lo = nd.i0;
                            if (point_enclosure_matches_box(mov_pts, lbs)) {
                                st_vec.push_back(Item{lbs, nd.sub0});
                            }
                            if (point_enclosure_matches_box(mov_pts, rbs)) {
                                st_vec.push_back(Item{rbs, nd.sub1});
                            }
                        } else {
                            // Pruned by Interval, Cone, or Farkas while containing a feasible optimal point!
                            ++sum.false_exclusions;
                        }
                    }
                    if (walk_local_hits == 0) ++sum.false_exclusions;
                }
            }
        }
    }
    return sum;
}

// Same non-exclusion stress test directly on an immutable JSON tree (Clock 1A certificate)
inline StressWalkSummary run_non_exclusion_stress_json(
    const JsonArena& ja,
    uint32_t gt_obj,
    const std::vector<std::pair<RatBox, RatBox>>& cart_pts,
    const RatBox& z_box,
    const std::vector<std::pair<int, int>>& diam_frames,
    int64_t U,
    int64_t lo,
    const std::vector<BoxState>& roots
) {
    const int n_pts = static_cast<int>(cart_pts.size());
    const int64_t U2 = U * U;
    const RatBox u_rb{BigRat(U)};
    const RatBox one_rb{BigRat(1)};

    uint32_t nt_obj = ja.req_key(gt_obj, "nontrivial");
    const JNode& nt_nd = ja.at(nt_obj);
    std::vector<uint32_t> root_jnode(roots.size(), UINT32_MAX);
    for (uint32_t i = 0; i < nt_nd.len; ++i) {
        const JKV& kv = ja.obj_items[nt_nd.u.off + i];
        std::string_view ksv = ja.span_to_sv(kv.key_off, kv.key_len);
        int64_t r_idx = 0;
        std::from_chars(ksv.data(), ksv.data() + ksv.size(), r_idx);
        if (0 <= r_idx && static_cast<size_t>(r_idx) < roots.size()) {
            root_jnode[static_cast<size_t>(r_idx)] = kv.val_idx;
        }
    }

    StressWalkSummary sum{};
    for (size_t fi = 0; fi < diam_frames.size(); ++fi) {
        auto [a, b] = diam_frames[fi];
        RatBox vx = cart_pts[b].first - cart_pts[a].first;
        RatBox vy = cart_pts[b].second - cart_pts[a].second;
        std::vector<std::pair<RatBox, RatBox>> norm(n_pts);
        for (int i = 0; i < n_pts; ++i) {
            RatBox dx = cart_pts[i].first - cart_pts[a].first;
            RatBox dy = cart_pts[i].second - cart_pts[a].second;
            norm[i] = {(dx * vx + dy * vy) / z_box, (dy * vx - dx * vy) / z_box};
        }

        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                std::vector<PtBox> mov_pts;
                mov_pts.reserve(n_pts - 2);
                for (int i = 0; i < n_pts; ++i) {
                    if (i == a || i == b) continue;
                    RatBox xb = (sx ? (one_rb - norm[i].first) : norm[i].first) * u_rb;
                    RatBox yb = (sy ? (-norm[i].second) : norm[i].second) * u_rb;
                    mov_pts.push_back(PtBox{ratbox_to_outer_int_seg(xb), ratbox_to_outer_int_seg(yb)});
                }

                for (size_t r_idx = 0; r_idx < roots.size(); ++r_idx) {
                    if (!point_enclosure_matches_box(mov_pts, roots[r_idx])) continue;
                    ++sum.total_canonical_walks;

                    struct Item { BoxState box; uint32_t jn; };
                    std::vector<Item> st_vec = {Item{roots[r_idx], root_jnode[r_idx]}};
                    int walk_local_hits = 0;

                    while (!st_vec.empty()) {
                        Item cur = st_vec.back();
                        st_vec.pop_back();
                        BoxState pts;
                        bool ne = propagate_exact(cur.box, lo, U2, pts);
                        if (!ne || !point_enclosure_matches_box(mov_pts, pts)) {
                            ++sum.false_exclusions;
                            continue;
                        }
                        bool is_zero = (cur.jn == UINT32_MAX) ||
                                       (ja.is_strict_int64(cur.jn) && ja.as_int64(cur.jn) == 0);
                        if (is_zero) {
                            ++sum.false_exclusions;
                            continue;
                        }
                        uint32_t head = ja.arr_elem(cur.jn, 0);
                        if (ja.at(head).kind == JKind::Str) {
                            if (ja.as_str(head) == "L") {
                                ++walk_local_hits;
                                ++sum.total_local_terminal_branches;
                            } else {
                                ++sum.false_exclusions;
                            }
                        } else {
                            int64_t idx = ja.as_int64(head);
                            int64_t ax = ja.as_int64(ja.arr_elem(cur.jn, 1));
                            int64_t cut = ja.as_int64(ja.arr_elem(cur.jn, 2));
                            uint32_t l_jn = ja.arr_elem(cur.jn, 3);
                            uint32_t r_jn = ja.arr_elem(cur.jn, 4);
                            BoxState lbs = pts, rbs = pts;
                            lbs.pts[idx][ax].hi = cut;
                            rbs.pts[idx][ax].lo = cut;
                            if (point_enclosure_matches_box(mov_pts, lbs)) st_vec.push_back(Item{lbs, l_jn});
                            if (point_enclosure_matches_box(mov_pts, rbs)) st_vec.push_back(Item{rbs, r_jn});
                        }
                    }
                    if (walk_local_hits == 0) ++sum.false_exclusions;
                }
            }
        }
    }
    return sum;
}

// ---------------------------------------------------------------------------
// Standalone Verify Subcommand (Used by T1..T10 Tamper Runner)
// ---------------------------------------------------------------------------

int cmd_verify_n11_cert(const std::string& cert_path, int n_threads) {
    try {
        std::string raw = read_raw_or_gzip_file(cert_path);
        JsonArena ja;
        ja.parse(std::move(raw));
        uint32_t gt = ja.req_key(ja.root, "global_tree");
        int64_t U = ja.as_int64(ja.req_key(gt, "grid_U"));
        verify_check(U == DEFAULT_U, "grid_U != 2^25");
        N11CoreVerified cv = verify_n11_core_and_frames(ja, ja.root, U);
        GridEnumResult gr = enumerate_canonical_roots(11, U, cv.L11, 1);
        verify_check(gr.roots.size() == 75790, "expected 75,790 Grid B roots");
        replay_json_global_tree(ja, gt, gr.roots, cv.frames, cv.L11, U, false, n_threads, false);
        std::cout << "PASS\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "REJECT: " << ex.what() << "\n";
        return 1;
    }
}

// ---------------------------------------------------------------------------
// Median / Min / Max Helper for R_rep = 5 Timed Runs
// ---------------------------------------------------------------------------

struct TimingSummary {
    double median_sec = 0.0;
    double min_sec = 0.0;
    double max_sec = 0.0;
    std::vector<double> runs_sec;
};

template <typename Fn>
TimingSummary benchmark_reps(int n_reps, bool do_warmup, Fn&& fn) {
    if (do_warmup) fn();
    std::vector<double> ts;
    ts.reserve(n_reps);
    for (int r = 0; r < n_reps; ++r) {
        auto t0 = Clock::now();
        fn();
        auto t1 = Clock::now();
        ts.push_back(elapsed_sec(t0, t1));
    }
    std::vector<double> sorted_ts = ts;
    std::sort(sorted_ts.begin(), sorted_ts.end());
    return TimingSummary{
        sorted_ts[sorted_ts.size() / 2],
        sorted_ts.front(),
        sorted_ts.back(),
        std::move(ts)
    };
}

inline std::string json_escape(std::string_view sv) {
    std::string out;
    out.reserve(sv.size() + 8);
    for (char c : sv) {
        if (c == '"') out += "\\\"";
        else if (c == '\\') out += "\\\\";
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else if (c == '\t') out += "\\t";
        else out.push_back(c);
    }
    return out;
}

// ---------------------------------------------------------------------------
// Subcommand: `probe02` (Benchmark 1 Full Suite)
// ---------------------------------------------------------------------------

int cmd_probe02(const std::string& huang_path,
                const std::string& n11_cert_path,
                const std::vector<std::pair<std::string, std::string>>& tamper_files,
                const std::string& out_json_path) {
    const int max_threads = omp_get_max_threads();
    const int threads_18 = std::min(18, max_threads);
    std::cerr << "[Probe 0.2 C++] Starting on " << threads_18 << " threads (HiGHS " << highsVersion() << ")...\n";

    // -----------------------------------------------------------------------
    // 1. Clock 1A: Immutable Replay on Huang n=9 & Frozen n=11
    // -----------------------------------------------------------------------
    auto t_n9_load0 = Clock::now();
    JsonArena ja9;
    ja9.parse(read_raw_or_gzip_file(huang_path));
    N9CoreVerified cv9 = verify_n9_core_and_frames(ja9, ja9.root);
    uint32_t gt9 = ja9.req_key(ja9.root, "global_tree");
    GridEnumResult gr9 = enumerate_canonical_roots(9, DEFAULT_U, cv9.L9, 0);
    verify_check(gr9.roots.size() == 15873, "n=9 canonical root count != 15,873");
    double n9_parse_and_core_sec = elapsed_sec(t_n9_load0, Clock::now());

    ReplayStats rep9_check{};
    TimingSummary t1a_n9_1t = benchmark_reps(5, true, [&]() {
        rep9_check = replay_json_global_tree(ja9, gt9, gr9.roots, cv9.frames, cv9.L9, DEFAULT_U, true, 1, false);
    });
    TimingSummary t1a_n9_18t = benchmark_reps(5, true, [&]() {
        rep9_check = replay_json_global_tree(ja9, gt9, gr9.roots, cv9.frames, cv9.L9, DEFAULT_U, true, threads_18, false);
    });
    verify_check(rep9_check.counts.total_leaves() == 27132 &&
                 rep9_check.counts.interval == 21032 &&
                 rep9_check.counts.dual == 6087 &&
                 rep9_check.counts.local == 13 &&
                 rep9_check.counts.split == 11259 &&
                 rep9_check.counts.max_depth == 53,
                 "Clock 1A n=9 exact leaf parity failed");
    std::cerr << "[Clock 1A n=9] 27,132 leaves verified! 1t=" << t1a_n9_1t.median_sec
              << "s, 18t=" << t1a_n9_18t.median_sec << "s\n";

    // Frozen n=11 end-to-end & pure tree-replay timings
    auto t_n11_e2e0 = Clock::now();
    JsonArena ja11;
    ja11.parse(read_raw_or_gzip_file(n11_cert_path));
    N11CoreVerified cv11 = verify_n11_core_and_frames(ja11, ja11.root, DEFAULT_U);
    uint32_t gt11 = ja11.req_key(ja11.root, "global_tree");
    GridEnumResult gr11 = enumerate_canonical_roots(11, DEFAULT_U, cv11.L11, 1);
    verify_check(gr11.roots.size() == 75790, "n=11 canonical root count != 75,790");
    double n11_decompress_parse_core_enum_sec = elapsed_sec(t_n11_e2e0, Clock::now());

    ReplayStats rep11_check{};
    TimingSummary t1a_n11_1t = benchmark_reps(5, true, [&]() {
        rep11_check = replay_json_global_tree(ja11, gt11, gr11.roots, cv11.frames, cv11.L11, DEFAULT_U, false, 1, false);
    });
    TimingSummary t1a_n11_18t = benchmark_reps(5, true, [&]() {
        rep11_check = replay_json_global_tree(ja11, gt11, gr11.roots, cv11.frames, cv11.L11, DEFAULT_U, false, threads_18, false);
    });

    verify_check(cv11.L11 == 136932555224861LL &&
                 rep11_check.counts.total_leaves() == 877040 &&
                 rep11_check.counts.interval == 281255 &&
                 rep11_check.counts.dual == 467159 &&
                 rep11_check.counts.cone == 128574 &&
                 rep11_check.counts.local == 52 &&
                 rep11_check.counts.split == 801250 &&
                 rep11_check.counts.max_depth == 66,
                 "Clock 1A n=11 exact leaf parity failed");
    verify_check(rep11_check.local_by_frame[0] == 9 &&
                 rep11_check.local_by_frame[1] == 2 &&
                 rep11_check.local_by_frame[2] == 6 &&
                 rep11_check.local_by_frame[3] == 7 &&
                 rep11_check.local_by_frame[4] == 14 &&
                 rep11_check.local_by_frame[5] == 14,
                 "Clock 1A n=11 local_leaves_by_frame parity failed");

    // Dedicated single-thread instrumented pass for exact per-leaf-type microseconds
    ReplayStats rep11_prof = replay_json_global_tree(
        ja11, gt11, gr11.roots, cv11.frames, cv11.L11, DEFAULT_U, false, 1, true
    );
    double t_iv_us = (static_cast<double>(rep11_prof.ns_iv) / 1000.0) / static_cast<double>(rep11_prof.counts.interval);
    double t_cone_us = (static_cast<double>(rep11_prof.ns_cone) / 1000.0) / static_cast<double>(rep11_prof.counts.cone);
    double t_farkas_us = (static_cast<double>(rep11_prof.ns_farkas) / 1000.0) / static_cast<double>(rep11_prof.counts.dual);
    double t_local_us = (static_cast<double>(rep11_prof.ns_local) / 1000.0) / static_cast<double>(rep11_prof.counts.local);

    std::cerr << "[Clock 1A n=11] 877,040 leaves verified! parse+core=" << n11_decompress_parse_core_enum_sec
              << "s, 1t_tree=" << t1a_n11_1t.median_sec << "s, 18t_tree=" << t1a_n11_18t.median_sec << "s\n";

    // -----------------------------------------------------------------------
    // 2. Non-Exclusion Stress on Frozen Certificates (6 B_10*+rattler & 12 S*)
    // -----------------------------------------------------------------------
    std::vector<std::pair<RatBox, RatBox>> b10_plus_rat = cv11.cart_boxes;
    b10_plus_rat.emplace_back(RatBox(BigRat(451103, 1000000)), RatBox(BigRat(950717, 1000000)));
    StressWalkSummary stress_1a_n11 = run_non_exclusion_stress_json(
        ja11, gt11, b10_plus_rat, cv11.z_box, cv11.diam_edges, DEFAULT_U, cv11.L11, gr11.roots
    );
    StressWalkSummary stress_1a_n9 = run_non_exclusion_stress_json(
        ja9, gt9, cv9.cart_boxes, cv9.r_box, cv9.far_edges, DEFAULT_U, cv9.L9, gr9.roots
    );
    verify_check(stress_1a_n11.total_canonical_walks == 6 && stress_1a_n11.false_exclusions == 0,
                 "Stress 1A failed on B_10* U {p_11^cert}");
    verify_check(stress_1a_n9.total_canonical_walks == 12 && stress_1a_n9.false_exclusions == 0,
                 "Stress 1A failed on 12 canonical walks of Huang S*");
    std::cerr << "[Stress 1A] 6/6 B_10*+rattler walks & 12/12 S* walks verified (0 false exclusions)!\n";

    // -----------------------------------------------------------------------
    // 3. 10 Concrete Tamper Fixtures (T1..T10)
    // -----------------------------------------------------------------------
    struct TamperRecord {
        std::string id;
        bool rejected = false;
        std::string reason;
    };
    std::vector<TamperRecord> tamper_results;
    int tamper_reject_count = 0;
    for (const auto& [tid, tpath] : tamper_files) {
        TamperRecord rec{tid, false, ""};
        try {
            std::string raw_t = read_raw_or_gzip_file(tpath);
            JsonArena jat;
            jat.parse(std::move(raw_t));
            uint32_t gtt = jat.req_key(jat.root, "global_tree");
            int64_t Ut = jat.as_int64(jat.req_key(gtt, "grid_U"));
            verify_check(Ut == DEFAULT_U, "grid_U != 2^25");
            N11CoreVerified cvt = verify_n11_core_and_frames(jat, jat.root, Ut);
            GridEnumResult grt = enumerate_canonical_roots(11, Ut, cvt.L11, 1);
            verify_check(grt.roots.size() == 75790, "expected 75,790 Grid B roots");
            replay_json_global_tree(jat, gtt, grt.roots, cvt.frames, cvt.L11, Ut, false, threads_18, false);
            rec.rejected = false;
            rec.reason = "UNEXPECTED_ACCEPT";
        } catch (const std::exception& ex) {
            rec.rejected = true;
            rec.reason = ex.what();
            ++tamper_reject_count;
        }
        std::cerr << "  [Tamper " << tid << "] rejected=" << rec.rejected << " (" << rec.reason << ")\n";
        tamper_results.push_back(std::move(rec));
    }

    // -----------------------------------------------------------------------
    // 4. Top-500 n=11 Roots Farkas Recovery Test (HiGHS Dual Simplex)
    // -----------------------------------------------------------------------
    std::vector<int> order_n11(gr11.roots.size());
    std::iota(order_n11.begin(), order_n11.end(), 0);
    std::sort(order_n11.begin(), order_n11.end(), [&](int a, int b) {
        if (rep11_check.root_max_depth[a] != rep11_check.root_max_depth[b]) {
            return rep11_check.root_max_depth[a] > rep11_check.root_max_depth[b];
        }
        if (rep11_check.root_leaves[a] != rep11_check.root_leaves[b]) {
            return rep11_check.root_leaves[a] > rep11_check.root_leaves[b];
        }
        return a < b;
    });
    verify_check(order_n11.size() >= 500, "fewer than 500 n=11 roots");
    std::vector<int> top500_roots(order_n11.begin(), order_n11.begin() + 500);

    const auto orients11 = build_orientations(cv11.frames, DEFAULT_U);
    auto t_top500_0 = Clock::now();
    uint64_t top500_infeas = 0;
    uint64_t top500_verified = 0;
    TreeCounts top500_counts{};
    std::vector<ProofTreeArena> top500_arenas(500);

    #pragma omp parallel num_threads(threads_18)
    {
        HighsFarkasSolver lp_solver;
        uint64_t loc_infeas = 0, loc_ver = 0;
        TreeCounts loc_tc{};

        #pragma omp for schedule(dynamic, 1)
        for (int k = 0; k < 500; ++k) {
            int r_idx = top500_roots[k];
            TreeCounts rc{};
            build_cert_tree_for_root(
                gr11.roots[r_idx], cv11.L11, DEFAULT_U, DEFAULT_U2,
                cv11.frames, orients11, true, true, lp_solver,
                top500_arenas[k], rc, loc_infeas, loc_ver
            );
            TreeCounts vrc = verify_arena_tree_for_root(
                gr11.roots[r_idx], top500_arenas[k], cv11.frames, cv11.L11, DEFAULT_U, DEFAULT_U2
            );
            verify_check(rc.total_leaves() == vrc.total_leaves() && rc.split == vrc.split,
                         "Top-500 arena replay mismatch");
            loc_tc.add(rc);
        }

        #pragma omp critical
        {
            top500_infeas += loc_infeas;
            top500_verified += loc_ver;
            top500_counts.add(loc_tc);
        }
    }
    double top500_sec = elapsed_sec(t_top500_0, Clock::now());
    double farkas_recovery_rate = (top500_infeas > 0)
        ? (static_cast<double>(top500_verified) / static_cast<double>(top500_infeas))
        : 0.0;
    std::cerr << "[Top-500 Farkas] elapsed=" << top500_sec << "s, leaves=" << top500_counts.total_leaves()
              << ", lp_infeasible=" << top500_infeas << ", exact_verified=" << top500_verified
              << ", recovery_rate=" << std::fixed << std::setprecision(6) << farkas_recovery_rate << "\n";

    // Free Top-500 arenas before full Clock 1B runs
    std::vector<ProofTreeArena>().swap(top500_arenas);

    // -----------------------------------------------------------------------
    // 5. Clock 1B: Fresh 18-Core Production + Independent Replay (n=9 & n=11)
    // -----------------------------------------------------------------------
    const auto orients9 = build_orientations(cv9.frames, DEFAULT_U);

    // 5a. Full n = 9 (15,873 roots) — run both Huang-exact rule set (no cone) and v3 rule set (with cone)
    auto run_clock1b_forest = [&](const std::vector<BoxState>& roots_vec,
                                  int64_t lo,
                                  const std::vector<LocalFrame>& frms,
                                  const std::vector<OrientationTpl>& orients,
                                  bool use_cone,
                                  bool use_freeze,
                                  std::vector<ProofTreeArena>& arenas_out) {
        const size_t nr = roots_vec.size();
        arenas_out.assign(nr, ProofTreeArena{});
        TreeCounts prod_counts{};
        uint64_t lp_inf = 0, lp_ver = 0;

        auto tp0 = Clock::now();
        // Depth-0 fast parallel sweep + dynamic scheduling on non-d0 roots sorted by post-d0 perimeter desc
        std::vector<std::pair<int64_t, size_t>> non_d0;
        #pragma omp parallel num_threads(threads_18)
        {
            std::vector<std::pair<int64_t, size_t>> loc_todo;
            uint64_t loc_d0_iv = 0;
            #pragma omp for schedule(static, 256)
            for (size_t i = 0; i < nr; ++i) {
                BoxState bs;
                if (!propagate_exact(roots_vec[i], lo, DEFAULT_U2, bs)) {
                    arenas_out[i].nodes.push_back(CertNode{CertOp::Interval});
                    arenas_out[i].root_id = 0;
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

        #pragma omp parallel num_threads(threads_18)
        {
            HighsFarkasSolver lp_solver;
            TreeCounts loc_tc{};
            uint64_t l_inf = 0, l_ver = 0;

            #pragma omp for schedule(dynamic, 1)
            for (size_t idx = 0; idx < non_d0.size(); ++idx) {
                size_t r_idx = non_d0[idx].second;
                TreeCounts rc{};
                build_cert_tree_for_root(
                    roots_vec[r_idx], lo, DEFAULT_U, DEFAULT_U2,
                    frms, orients, use_cone, use_freeze, lp_solver,
                    arenas_out[r_idx], rc, l_inf, l_ver
                );
                loc_tc.add(rc);
            }
            #pragma omp critical
            {
                prod_counts.add(loc_tc);
                lp_inf += l_inf;
                lp_ver += l_ver;
            }
        }
        double prod_sec = elapsed_sec(tp0, Clock::now());
        verify_check(prod_counts.total_leaves() == nr + prod_counts.split,
                     "Clock 1B production partition identity failed");

        // Independent 18-thread Layer-1 replay verification (timed separately!)
        TreeCounts rep_counts{};
        auto tr0 = Clock::now();
        #pragma omp parallel num_threads(threads_18)
        {
            TreeCounts loc_rc{};
            #pragma omp for schedule(dynamic, 64)
            for (size_t i = 0; i < nr; ++i) {
                TreeCounts c = verify_arena_tree_for_root(
                    roots_vec[i], arenas_out[i], frms, lo, DEFAULT_U, DEFAULT_U2
                );
                loc_rc.add(c);
            }
            #pragma omp critical
            {
                rep_counts.add(loc_rc);
            }
        }
        double rep_sec = elapsed_sec(tr0, Clock::now());
        verify_check(rep_counts.total_leaves() == prod_counts.total_leaves() &&
                     rep_counts.interval == prod_counts.interval &&
                     rep_counts.cone == prod_counts.cone &&
                     rep_counts.dual == prod_counts.dual &&
                     rep_counts.local == prod_counts.local &&
                     rep_counts.split == prod_counts.split &&
                     rep_counts.max_depth == prod_counts.max_depth,
                     "Clock 1B independent replay count mismatch");

        return std::make_tuple(prod_counts, prod_sec, rep_sec, lp_inf, lp_ver, non_d0.size());
    };

    std::vector<ProofTreeArena> arenas_n9_nocone;
    auto [c1b_n9_nc_counts, c1b_n9_nc_prod_s, c1b_n9_nc_rep_s, c1b_n9_nc_inf, c1b_n9_nc_ver, n9_nond0] =
        run_clock1b_forest(gr9.roots, cv9.L9, cv9.frames, orients9, false, false, arenas_n9_nocone);
    StressWalkSummary stress_1b_n9_nc = run_non_exclusion_stress_arena(
        cv9.cart_boxes, cv9.r_box, cv9.far_edges, DEFAULT_U, cv9.L9, gr9.roots, arenas_n9_nocone
    );
    verify_check(stress_1b_n9_nc.total_canonical_walks == 12 && stress_1b_n9_nc.false_exclusions == 0,
                 "Clock 1B n=9 (no-cone) false exclusion on S*");
    std::vector<ProofTreeArena>().swap(arenas_n9_nocone);

    std::vector<ProofTreeArena> arenas_n9_cone;
    auto [c1b_n9_c_counts, c1b_n9_c_prod_s, c1b_n9_c_rep_s, c1b_n9_c_inf, c1b_n9_c_ver, _n9_nd0_2] =
        run_clock1b_forest(gr9.roots, cv9.L9, cv9.frames, orients9, true, false, arenas_n9_cone);
    StressWalkSummary stress_1b_n9_c = run_non_exclusion_stress_arena(
        cv9.cart_boxes, cv9.r_box, cv9.far_edges, DEFAULT_U, cv9.L9, gr9.roots, arenas_n9_cone
    );
    verify_check(stress_1b_n9_c.total_canonical_walks == 12 && stress_1b_n9_c.false_exclusions == 0,
                 "Clock 1B n=9 (with-cone) false exclusion on S*");
    std::vector<ProofTreeArena>().swap(arenas_n9_cone);

    std::cerr << "[Clock 1B n=9] no_cone: leaves=" << c1b_n9_nc_counts.total_leaves()
              << " (prod=" << c1b_n9_nc_prod_s << "s, rep=" << c1b_n9_nc_rep_s << "s) | "
              << "with_cone: leaves=" << c1b_n9_c_counts.total_leaves()
              << " (prod=" << c1b_n9_c_prod_s << "s, rep=" << c1b_n9_c_rep_s << "s)\n";

    // 5b. Full n = 11 (75,790 roots)
    std::vector<ProofTreeArena> arenas_n11;
    auto [c1b_n11_counts, c1b_n11_prod_s, c1b_n11_rep_s, c1b_n11_inf, c1b_n11_ver, n11_nond0] =
        run_clock1b_forest(gr11.roots, cv11.L11, cv11.frames, orients11, true, true, arenas_n11);
    StressWalkSummary stress_1b_n11 = run_non_exclusion_stress_arena(
        b10_plus_rat, cv11.z_box, cv11.diam_edges, DEFAULT_U, cv11.L11, gr11.roots, arenas_n11
    );
    verify_check(stress_1b_n11.total_canonical_walks == 6 && stress_1b_n11.false_exclusions == 0,
                 "Clock 1B n=11 false exclusion on B_10* U {p_11^cert}");
    std::vector<ProofTreeArena>().swap(arenas_n11);

    double peak_rss_mib = get_peak_rss_mib();
    std::cerr << "[Clock 1B n=11] ALL 75,790 roots produced & verified! leaves="
              << c1b_n11_counts.total_leaves() << ", prod=" << c1b_n11_prod_s
              << "s, rep=" << c1b_n11_rep_s << "s, peak_rss=" << peak_rss_mib << " MiB\n";

    // -----------------------------------------------------------------------
    // Write Raw Probe 0.2 Metrics JSON
    // -----------------------------------------------------------------------
    std::ofstream ofs(out_json_path);
    verify_check(static_cast<bool>(ofs), "Failed to open output JSON: " + out_json_path);
    ofs << std::fixed << std::setprecision(6);

    auto write_counts = [&](const TreeCounts& tc) {
        ofs << "{\"interval\":" << tc.interval
            << ",\"cone\":" << tc.cone
            << ",\"dual\":" << tc.dual
            << ",\"local\":" << tc.local
            << ",\"split\":" << tc.split
            << ",\"total_leaves\":" << tc.total_leaves()
            << ",\"max_depth\":" << tc.max_depth << "}";
    };
    auto write_timing = [&](const TimingSummary& ts, uint64_t leaves) {
        ofs << "{\"median_sec\":" << ts.median_sec
            << ",\"min_sec\":" << ts.min_sec
            << ",\"max_sec\":" << ts.max_sec
            << ",\"leaves_per_sec_median\":" << (static_cast<double>(leaves) / ts.median_sec)
            << ",\"runs_sec\":[";
        for (size_t i = 0; i < ts.runs_sec.size(); ++i) {
            if (i) ofs << ",";
            ofs << ts.runs_sec[i];
        }
        ofs << "]}";
    };

    const double cpu_py_sec = 348.139;
    const double cpu_py_lps = 877040.0 / cpu_py_sec;
    const double n11_1t_e2e_sec = n11_decompress_parse_core_enum_sec + t1a_n11_1t.median_sec;
    const double n11_18t_e2e_sec = n11_decompress_parse_core_enum_sec + t1a_n11_18t.median_sec;

    ofs << "{\n"
        << "  \"threads_used\": " << threads_18 << ",\n"
        << "  \"highs_version\": \"" << json_escape(highsVersion()) << "\",\n"
        << "  \"peak_rss_mib\": " << peak_rss_mib << ",\n"
        << "  \"cpu_py_reference\": {\"elapsed_sec\": " << cpu_py_sec
        << ", \"leaves\": 877040, \"leaves_per_sec\": " << cpu_py_lps << "},\n"
        << "  \"clock_1a\": {\n"
        << "    \"parity_diff\": 0,\n"
        << "    \"n9\": {\n"
        << "      \"roots\": 15873,\n"
        << "      \"parse_and_core_algebra_sec\": " << n9_parse_and_core_sec << ",\n"
        << "      \"counts\": ";
    write_counts(rep9_check.counts);
    ofs << ",\n      \"tree_replay_1t\": ";
    write_timing(t1a_n9_1t, 27132);
    ofs << ",\n      \"tree_replay_18t\": ";
    write_timing(t1a_n9_18t, 27132);
    ofs << "\n    },\n"
        << "    \"n11\": {\n"
        << "      \"roots\": 75790,\n"
        << "      \"L_11\": " << cv11.L11 << ",\n"
        << "      \"decompress_parse_core_enum_sec\": " << n11_decompress_parse_core_enum_sec << ",\n"
        << "      \"counts\": ";
    write_counts(rep11_check.counts);
    ofs << ",\n      \"local_leaves_by_frame\": {"
        << "\"0\":" << rep11_check.local_by_frame[0] << ",\"1\":" << rep11_check.local_by_frame[1]
        << ",\"2\":" << rep11_check.local_by_frame[2] << ",\"3\":" << rep11_check.local_by_frame[3]
        << ",\"4\":" << rep11_check.local_by_frame[4] << ",\"5\":" << rep11_check.local_by_frame[5] << "},\n"
        << "      \"tree_replay_1t\": ";
    write_timing(t1a_n11_1t, 877040);
    ofs << ",\n      \"tree_replay_18t\": ";
    write_timing(t1a_n11_18t, 877040);
    ofs << ",\n      \"end_to_end_1t_sec\": " << n11_1t_e2e_sec
        << ",\n      \"end_to_end_18t_sec\": " << n11_18t_e2e_sec
        << ",\n      \"speedup_tree_1t_vs_cpu_py\": " << (cpu_py_sec / t1a_n11_1t.median_sec)
        << ",\n      \"speedup_tree_18t_vs_cpu_py\": " << (cpu_py_sec / t1a_n11_18t.median_sec)
        << ",\n      \"speedup_e2e_1t_vs_cpu_py\": " << (cpu_py_sec / n11_1t_e2e_sec)
        << ",\n      \"speedup_e2e_18t_vs_cpu_py\": " << (cpu_py_sec / n11_18t_e2e_sec)
        << ",\n      \"per_leaf_type_microseconds_1t\": {"
        << "\"t_iv_us\":" << t_iv_us
        << ",\"t_cone_us\":" << t_cone_us
        << ",\"t_farkas_us\":" << t_farkas_us
        << ",\"t_local_us\":" << t_local_us << "}\n"
        << "    }\n"
        << "  },\n"
        << "  \"stress_and_tamper\": {\n"
        << "    \"false_exclusions\": "
        << (stress_1a_n11.false_exclusions + stress_1a_n9.false_exclusions +
            stress_1b_n9_nc.false_exclusions + stress_1b_n9_c.false_exclusions +
            stress_1b_n11.false_exclusions) << ",\n"
        << "    \"b10_plus_rattler_6_frames_clock1a\": {\"canonical_walks\":" << stress_1a_n11.total_canonical_walks
        << ",\"local_terminal_branches\":" << stress_1a_n11.total_local_terminal_branches
        << ",\"false_exclusions\":" << stress_1a_n11.false_exclusions << "},\n"
        << "    \"b10_plus_rattler_6_frames_clock1b\": {\"canonical_walks\":" << stress_1b_n11.total_canonical_walks
        << ",\"local_terminal_branches\":" << stress_1b_n11.total_local_terminal_branches
        << ",\"false_exclusions\":" << stress_1b_n11.false_exclusions << "},\n"
        << "    \"huang_s9_12_walks_clock1a\": {\"canonical_walks\":" << stress_1a_n9.total_canonical_walks
        << ",\"local_terminal_branches\":" << stress_1a_n9.total_local_terminal_branches
        << ",\"false_exclusions\":" << stress_1a_n9.false_exclusions << "},\n"
        << "    \"huang_s9_12_walks_clock1b\": {\"canonical_walks\":" << stress_1b_n9_c.total_canonical_walks
        << ",\"local_terminal_branches\":" << stress_1b_n9_c.total_local_terminal_branches
        << ",\"false_exclusions\":" << stress_1b_n9_c.false_exclusions << "},\n"
        << "    \"tamper_total\": " << tamper_results.size() << ",\n"
        << "    \"tamper_rejections\": " << tamper_reject_count << ",\n"
        << "    \"tamper_fixtures\": [\n";
    for (size_t i = 0; i < tamper_results.size(); ++i) {
        const auto& tr = tamper_results[i];
        ofs << "      {\"id\":\"" << json_escape(tr.id) << "\",\"rejected\":"
            << (tr.rejected ? "true" : "false")
            << ",\"reason\":\"" << json_escape(tr.reason) << "\"}"
            << (i + 1 < tamper_results.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n"
        << "  },\n"
        << "  \"top500_farkas\": {\n"
        << "    \"n_roots\": 500,\n"
        << "    \"top5_root_indices\": [" << top500_roots[0] << "," << top500_roots[1] << ","
        << top500_roots[2] << "," << top500_roots[3] << "," << top500_roots[4] << "],\n"
        << "    \"elapsed_sec_18t\": " << top500_sec << ",\n"
        << "    \"counts\": ";
    write_counts(top500_counts);
    ofs << ",\n    \"n_lp_infeasible_attempts\": " << top500_infeas
        << ",\n    \"n_exact_int_verified\": " << top500_verified
        << ",\n    \"farkas_recovery_rate\": " << farkas_recovery_rate << "\n"
        << "  },\n"
        << "  \"clock_1b\": {\n"
        << "    \"n9_no_cone\": {\n"
        << "      \"roots\": 15873,\n"
        << "      \"non_d0_roots\": " << n9_nond0 << ",\n"
        << "      \"production_sec_18t\": " << c1b_n9_nc_prod_s << ",\n"
        << "      \"replay_sec_18t\": " << c1b_n9_nc_rep_s << ",\n"
        << "      \"production_plus_replay_sec_18t\": " << (c1b_n9_nc_prod_s + c1b_n9_nc_rep_s) << ",\n"
        << "      \"production_leaves_per_sec_18t\": " << (static_cast<double>(c1b_n9_nc_counts.total_leaves()) / c1b_n9_nc_prod_s) << ",\n"
        << "      \"production_plus_replay_leaves_per_sec_18t\": "
        << (static_cast<double>(c1b_n9_nc_counts.total_leaves()) / (c1b_n9_nc_prod_s + c1b_n9_nc_rep_s)) << ",\n"
        << "      \"n_lp_infeasible_attempts\": " << c1b_n9_nc_inf << ",\n"
        << "      \"n_exact_int_verified\": " << c1b_n9_nc_ver << ",\n"
        << "      \"counts\": ";
    write_counts(c1b_n9_nc_counts);
    ofs << "\n    },\n"
        << "    \"n9_with_cone\": {\n"
        << "      \"roots\": 15873,\n"
        << "      \"production_sec_18t\": " << c1b_n9_c_prod_s << ",\n"
        << "      \"replay_sec_18t\": " << c1b_n9_c_rep_s << ",\n"
        << "      \"production_plus_replay_sec_18t\": " << (c1b_n9_c_prod_s + c1b_n9_c_rep_s) << ",\n"
        << "      \"production_leaves_per_sec_18t\": " << (static_cast<double>(c1b_n9_c_counts.total_leaves()) / c1b_n9_c_prod_s) << ",\n"
        << "      \"production_plus_replay_leaves_per_sec_18t\": "
        << (static_cast<double>(c1b_n9_c_counts.total_leaves()) / (c1b_n9_c_prod_s + c1b_n9_c_rep_s)) << ",\n"
        << "      \"n_lp_infeasible_attempts\": " << c1b_n9_c_inf << ",\n"
        << "      \"n_exact_int_verified\": " << c1b_n9_c_ver << ",\n"
        << "      \"counts\": ";
    write_counts(c1b_n9_c_counts);
    ofs << "\n    },\n"
        << "    \"n11\": {\n"
        << "      \"roots\": 75790,\n"
        << "      \"non_d0_roots\": " << n11_nond0 << ",\n"
        << "      \"production_sec_18t\": " << c1b_n11_prod_s << ",\n"
        << "      \"replay_sec_18t\": " << c1b_n11_rep_s << ",\n"
        << "      \"production_plus_replay_sec_18t\": " << (c1b_n11_prod_s + c1b_n11_rep_s) << ",\n"
        << "      \"production_leaves_per_sec_18t\": " << (static_cast<double>(c1b_n11_counts.total_leaves()) / c1b_n11_prod_s) << ",\n"
        << "      \"production_plus_replay_leaves_per_sec_18t\": "
        << (static_cast<double>(c1b_n11_counts.total_leaves()) / (c1b_n11_prod_s + c1b_n11_rep_s)) << ",\n"
        << "      \"nontrivial_leaves_per_sec_18t\": "
        << (static_cast<double>(c1b_n11_counts.total_leaves() - (75790 - n11_nond0)) / (c1b_n11_prod_s + c1b_n11_rep_s)) << ",\n"
        << "      \"n_lp_infeasible_attempts\": " << c1b_n11_inf << ",\n"
        << "      \"n_exact_int_verified\": " << c1b_n11_ver << ",\n"
        << "      \"farkas_recovery_rate_full_n11\": "
        << (c1b_n11_inf > 0 ? static_cast<double>(c1b_n11_ver) / static_cast<double>(c1b_n11_inf) : 0.0) << ",\n"
        << "      \"counts\": ";
    write_counts(c1b_n11_counts);
    ofs << "\n    }\n"
        << "  }\n"
        << "}\n";
    ofs.close();
    return 0;
}

// ---------------------------------------------------------------------------
// Subcommands: `probe03-d0` and `probe03-run` (Benchmark 2a Stratified Census)
// ---------------------------------------------------------------------------

struct Probe03SpecInput {
    int n = 0;
    int n_core = 0;
    int64_t U = 0;
    int64_t lo = 0;
    std::vector<std::pair<int, int>> unit_edges;
    std::vector<std::pair<int, int>> diam_edges;
    std::vector<LocalFrame> frames;
    RatBox z_box;
    std::vector<std::pair<RatBox, RatBox>> cart_boxes;
};

inline Probe03SpecInput load_and_verify_probe03_spec(const std::string& spec_json_path) {
    JsonArena ja;
    ja.parse(read_raw_or_gzip_file(spec_json_path));
    uint32_t root = ja.root;
    Probe03SpecInput out;
    out.n = static_cast<int>(ja.as_int64(ja.req_key(root, "n")));
    out.n_core = static_cast<int>(ja.as_int64(ja.req_key(root, "n_core")));
    out.U = ja.as_int64(ja.req_key(root, "grid_U"));
    out.lo = ja.as_int64(ja.req_key(root, "lower_squared_grid"));
    verify_check(out.U == DEFAULT_U && out.n == out.n_core, "Probe 0.3 grid_U / n_core mismatch");

    auto parse_edges = [&](std::string_view key) {
        uint32_t arr = ja.req_key(root, key);
        std::vector<std::pair<int, int>> res;
        for (uint32_t i = 0; i < ja.arr_size(arr); ++i) {
            uint32_t e = ja.arr_elem(arr, i);
            res.emplace_back(static_cast<int>(ja.as_int64(ja.arr_elem(e, 0))),
                             static_cast<int>(ja.as_int64(ja.arr_elem(e, 1))));
        }
        return res;
    };
    out.unit_edges = parse_edges("unit_edges");
    out.diam_edges = parse_edges("diam_edges");

    uint32_t zb = ja.req_key(root, "z_bracket");
    BigRat z_lo = BigRat::from_str(ja.as_str(ja.arr_elem(zb, 0)));
    BigRat z_hi = BigRat::from_str(ja.as_str(ja.arr_elem(zb, 1)));
    BigRat u2_rat(out.U * out.U);
    verify_check(z_lo < z_hi &&
                 BigRat(out.lo) * z_hi <= u2_rat &&
                 BigRat(out.lo + 1) * z_lo > u2_rat,
                 "Probe 0.3 exact L_n = floor(U^2 / z_n*) bracket check failed");
    out.z_box = RatBox(z_lo, z_hi);

    uint32_t cb_arr = ja.req_key(root, "cart_boxes");
    verify_check(static_cast<int>(ja.arr_size(cb_arr)) == out.n, "cart_boxes len != n");
    for (int i = 0; i < out.n; ++i) {
        uint32_t pt = ja.arr_elem(cb_arr, static_cast<uint32_t>(i));
        uint32_t xb = ja.arr_elem(pt, 0);
        uint32_t yb = ja.arr_elem(pt, 1);
        out.cart_boxes.emplace_back(
            RatBox(BigRat::from_str(ja.as_str(ja.arr_elem(xb, 0))),
                   BigRat::from_str(ja.as_str(ja.arr_elem(xb, 1)))),
            RatBox(BigRat::from_str(ja.as_str(ja.arr_elem(yb, 0))),
                   BigRat::from_str(ja.as_str(ja.arr_elem(yb, 1))))
        );
    }

    // Pure-integer + exact +-1 center enclosure verification of all Lemma 3.1 frames!
    out.frames = parse_and_verify_lemma31_frames(
        ja, ja.req_key(root, "local_frames"),
        out.n_core, out.unit_edges, out.diam_edges, &out.cart_boxes, &out.z_box, out.U
    );
    return out;
}

int cmd_probe03_d0(const std::string& spec_json_path, const std::string& out_json_path) {
    const int threads_18 = std::min(18, omp_get_max_threads());
    auto t0 = Clock::now();
    Probe03SpecInput sp = load_and_verify_probe03_spec(spec_json_path);
    const auto orients = build_orientations(sp.frames, sp.U);

    auto t_enum0 = Clock::now();
    GridEnumResult gr = enumerate_canonical_roots(sp.n, sp.U, sp.lo, 2);  // Exact V_4 Grid B!
    double enum_sec = elapsed_sec(t_enum0, Clock::now());
    const size_t n_roots = gr.roots.size();
    if (sp.n == 10) verify_check(n_roots == 61726, "n=10 V_4 canonical roots != 61,726");
    if (sp.n == 12) verify_check(n_roots == 75114, "n=12 V_4 canonical roots != 75,114");

    // 100% Exact Depth-0 Partition across all V_4 roots on 18 cores
    auto t_d0_start = Clock::now();
    uint64_t d0_iv = 0, d0_loc = 0, d0_cone = 0, d0_dual = 0;

    struct SplitRootRecord {
        int root_idx = 0;
        int64_t perim_sum = 0;
        BoxState post_d0_box{};
    };
    std::vector<uint8_t> root_d0_tag(n_roots, 0);  // 0=iv, 1=loc, 2=cone, 3=dual, 4=split
    std::vector<BoxState> post_d0_boxes(n_roots);
    std::vector<int64_t> perim_sums(n_roots, 0);

    #pragma omp parallel num_threads(threads_18)
    {
        HighsFarkasSolver lp_solver;
        std::vector<FarkasPair> fcert;
        uint64_t l_iv = 0, l_loc = 0, l_cone = 0, l_dual = 0;
        uint64_t dummy_inf = 0, dummy_ver = 0;

        #pragma omp for schedule(dynamic, 64)
        for (size_t i = 0; i < n_roots; ++i) {
            BoxState bs;
            if (!propagate_exact(gr.roots[i], sp.lo, DEFAULT_U2, bs)) {
                root_d0_tag[i] = 0;
                ++l_iv;
                continue;
            }
            LocalCert lc;
            if (try_match_local(bs, sp.frames, orients, sp.U, lc)) {
                root_d0_tag[i] = 1;
                ++l_loc;
                continue;
            }
            ConeCert cc;
            if (try_cone_prune(bs, sp.U, DEFAULT_U2, cc)) {
                root_d0_tag[i] = 2;
                ++l_cone;
                continue;
            }
            if (lp_solver.try_farkas(bs, sp.lo, DEFAULT_U2, fcert, dummy_inf, dummy_ver)) {
                root_d0_tag[i] = 3;
                ++l_dual;
                continue;
            }
            root_d0_tag[i] = 4;
            post_d0_boxes[i] = bs;
            int64_t psum = 0;
            for (int p = 0; p < bs.n; ++p) {
                psum += (bs.pts[p].x.hi - bs.pts[p].x.lo) + (bs.pts[p].y.hi - bs.pts[p].y.lo);
            }
            perim_sums[i] = psum;
        }

        #pragma omp critical
        {
            d0_iv += l_iv;
            d0_loc += l_loc;
            d0_cone += l_cone;
            d0_dual += l_dual;
        }
    }
    double d0_sec = elapsed_sec(t_d0_start, Clock::now());

    // Non-exclusion soundness check on A_n* across all diameter frames x 4 V_4 orientations
    int a_star_canon_hits = 0;
    int a_star_false_excl = 0;
    const RatBox u_rb{BigRat(sp.U)};
    const RatBox one_rb{BigRat(1)};
    for (auto [a, b] : sp.diam_edges) {
        RatBox vx = sp.cart_boxes[b].first - sp.cart_boxes[a].first;
        RatBox vy = sp.cart_boxes[b].second - sp.cart_boxes[a].second;
        std::vector<std::pair<RatBox, RatBox>> norm(sp.n);
        for (int i = 0; i < sp.n; ++i) {
            RatBox dx = sp.cart_boxes[i].first - sp.cart_boxes[a].first;
            RatBox dy = sp.cart_boxes[i].second - sp.cart_boxes[a].second;
            norm[i] = {(dx * vx + dy * vy) / sp.z_box, (dy * vx - dx * vy) / sp.z_box};
        }
        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                std::vector<PtBox> mov_pts;
                for (int i = 0; i < sp.n; ++i) {
                    if (i == a || i == b) continue;
                    RatBox xb = (sx ? (one_rb - norm[i].first) : norm[i].first) * u_rb;
                    RatBox yb = (sy ? (-norm[i].second) : norm[i].second) * u_rb;
                    mov_pts.push_back(PtBox{ratbox_to_outer_int_seg(xb), ratbox_to_outer_int_seg(yb)});
                }
                for (size_t r_idx = 0; r_idx < n_roots; ++r_idx) {
                    if (!point_enclosure_matches_box(mov_pts, gr.roots[r_idx])) continue;
                    ++a_star_canon_hits;
                    // At depth 0, a root containing A_n* can ONLY be d0_local (tag 1) or split (tag 4)!
                    if (root_d0_tag[r_idx] != 1 && root_d0_tag[r_idx] != 4) {
                        ++a_star_false_excl;
                    }
                    if (root_d0_tag[r_idx] == 4 && !point_enclosure_matches_box(mov_pts, post_d0_boxes[r_idx])) {
                        ++a_star_false_excl;
                    }
                }
            }
        }
    }
    verify_check(a_star_canon_hits >= static_cast<int>(sp.diam_edges.size()) && a_star_false_excl == 0,
                 "Probe 0.3 depth-0 non-exclusion check failed on A_n*");

    std::vector<size_t> s_split_indices;
    for (size_t i = 0; i < n_roots; ++i) {
        if (root_d0_tag[i] == 4) s_split_indices.push_back(i);
    }
    uint64_t n_d0_total = d0_iv + d0_loc + d0_cone + d0_dual;
    verify_check(n_d0_total + s_split_indices.size() == n_roots, "d0 partition sum != n_roots");

    std::cerr << "[Probe 0.3 d0 n=" << sp.n << "] roots=" << n_roots
              << ", N_d0=" << n_d0_total << " (iv=" << d0_iv << ", loc=" << d0_loc
              << ", cone=" << d0_cone << ", dual=" << d0_dual << "), |S_split|="
              << s_split_indices.size() << " in " << d0_sec << "s (0 false excl on "
              << a_star_canon_hits << " A_" << sp.n << "* walks)\n";

    std::ofstream ofs(out_json_path);
    verify_check(static_cast<bool>(ofs), "Failed opening " + out_json_path);
    ofs << std::fixed << std::setprecision(6);
    ofs << "{\n"
        << "  \"n\": " << sp.n << ",\n"
        << "  \"lo\": " << sp.lo << ",\n"
        << "  \"n_roots\": " << n_roots << ",\n"
        << "  \"valid_cells\": " << gr.valid_cells << ",\n"
        << "  \"incompat_pairs\": " << gr.incompat_pairs << ",\n"
        << "  \"total_cliques\": " << gr.total_cliques << ",\n"
        << "  \"enum_sec\": " << enum_sec << ",\n"
        << "  \"d0_sec\": " << d0_sec << ",\n"
        << "  \"total_sec\": " << elapsed_sec(t0, Clock::now()) << ",\n"
        << "  \"a_star_canonical_walks\": " << a_star_canon_hits << ",\n"
        << "  \"a_star_false_exclusions\": " << a_star_false_excl << ",\n"
        << "  \"d0\": {\"interval\":" << d0_iv << ",\"local\":" << d0_loc
        << ",\"cone\":" << d0_cone << ",\"dual\":" << d0_dual
        << ",\"total\":" << n_d0_total << "},\n"
        << "  \"s_split_count\": " << s_split_indices.size() << ",\n"
        << "  \"s_split\": [\n";
    for (size_t k = 0; k < s_split_indices.size(); ++k) {
        size_t r_idx = s_split_indices[k];
        const BoxState& bs = post_d0_boxes[r_idx];
        ofs << "    {\"root_idx\":" << r_idx << ",\"perim_sum\":" << perim_sums[r_idx] << ",\"boxes\":[";
        for (int p = 0; p < bs.n; ++p) {
            if (p) ofs << ",";
            ofs << "[[" << bs.pts[p].x.lo << "," << bs.pts[p].x.hi << "],["
                << bs.pts[p].y.lo << "," << bs.pts[p].y.hi << "]]";
        }
        ofs << "]}" << (k + 1 < s_split_indices.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";
    return 0;
}

int cmd_probe03_run(const std::string& spec_json_path,
                    const std::string& census_in_path,
                    uint64_t b_cap,
                    int n_walks,
                    int d_max,
                    uint64_t walk_seed,
                    const std::string& out_json_path) {
    const int threads_18 = std::min(18, omp_get_max_threads());
    Probe03SpecInput sp = load_and_verify_probe03_spec(spec_json_path);
    const auto orients = build_orientations(sp.frames, sp.U);

    JsonArena ja;
    ja.parse(read_raw_or_gzip_file(census_in_path));
    uint32_t sel_arr = ja.req_key(ja.root, "selected_roots");
    const uint32_t n_sel = ja.arr_size(sel_arr);

    struct SelectedRoot {
        int root_idx = 0;
        int decile = -1;
        BoxState post_d0_box{};
    };
    std::vector<SelectedRoot> selected(n_sel);
    for (uint32_t i = 0; i < n_sel; ++i) {
        uint32_t item = ja.arr_elem(sel_arr, i);
        selected[i].root_idx = static_cast<int>(ja.as_int64(ja.req_key(item, "root_idx")));
        int64_t dk = ja.find_key(item, "decile");
        selected[i].decile = (dk >= 0) ? static_cast<int>(ja.as_int64(static_cast<uint32_t>(dk))) : -1;
        uint32_t barr = ja.req_key(item, "boxes");
        verify_check(static_cast<int>(ja.arr_size(barr)) == sp.n, "selected box point count != n");
        selected[i].post_d0_box.n = sp.n;
        for (int p = 0; p < sp.n; ++p) {
            uint32_t pb = ja.arr_elem(barr, static_cast<uint32_t>(p));
            uint32_t xb = ja.arr_elem(pb, 0);
            uint32_t yb = ja.arr_elem(pb, 1);
            selected[i].post_d0_box.pts[p].x = Seg{
                ja.as_int64(ja.arr_elem(xb, 0)), ja.as_int64(ja.arr_elem(xb, 1))
            };
            selected[i].post_d0_box.pts[p].y = Seg{
                ja.as_int64(ja.arr_elem(yb, 0)), ja.as_int64(ja.arr_elem(yb, 1))
            };
        }
    }

    // Step 2: Run exact B_cap = 500 B&B census across all selected roots on 18 cores
    auto t_cen0 = Clock::now();
    std::vector<BudgetedRootResult> cen_results(n_sel);
    #pragma omp parallel num_threads(threads_18)
    {
        HighsFarkasSolver lp_solver;
        #pragma omp for schedule(dynamic, 1)
        for (uint32_t i = 0; i < n_sel; ++i) {
            cen_results[i] = solve_root_budgeted_post_d0(
                selected[i].root_idx, selected[i].post_d0_box,
                sp.lo, sp.U, DEFAULT_U2, sp.frames, orients,
                b_cap, true, false, lp_solver
            );
        }
    }
    double census_sec = elapsed_sec(t_cen0, Clock::now());

    // Collect S_hard in ascending root_idx order for deterministic round-robin Knuth walk allocation
    std::vector<uint32_t> hard_sel_positions;
    for (uint32_t i = 0; i < n_sel; ++i) {
        if (!cen_results[i].closed) hard_sel_positions.push_back(i);
    }
    std::sort(hard_sel_positions.begin(), hard_sel_positions.end(), [&](uint32_t a, uint32_t b) {
        return selected[a].root_idx < selected[b].root_idx;
    });

    // Step 3: Allocate `n_walks` (5,000) Knuth walks round-robin across S_hard
    auto t_kn0 = Clock::now();
    std::vector<KnuthWalkResult> walks;
    if (!hard_sel_positions.empty() && n_walks > 0) {
        walks.resize(static_cast<size_t>(n_walks));
        const size_t n_hard = hard_sel_positions.size();
        #pragma omp parallel num_threads(threads_18)
        {
            HighsFarkasSolver lp_solver;
            #pragma omp for schedule(dynamic, 8)
            for (int w = 0; w < n_walks; ++w) {
                uint32_t sel_pos = hard_sel_positions[static_cast<size_t>(w) % n_hard];
                walks[w] = run_knuth_walk_post_d0(
                    w, selected[sel_pos].root_idx, selected[sel_pos].post_d0_box,
                    sp.lo, sp.U, DEFAULT_U2, sp.frames, orients,
                    d_max, walk_seed, true, false, lp_solver
                );
            }
        }
    }
    double knuth_sec = elapsed_sec(t_kn0, Clock::now());

    std::cerr << "[Probe 0.3 run n=" << sp.n << "] selected=" << n_sel
              << ", S_easy=" << (n_sel - hard_sel_positions.size())
              << ", S_hard=" << hard_sel_positions.size()
              << " (census=" << census_sec << "s, knuth_" << walks.size() << "=" << knuth_sec << "s)\n";

    auto status_str = [](WalkStatus ws) -> const char* {
        switch (ws) {
            case WalkStatus::Interval: return "interval";
            case WalkStatus::Local: return "local";
            case WalkStatus::Cone: return "cone";
            case WalkStatus::Dual: return "dual";
            case WalkStatus::DepthCapped: return "depth_capped";
            case WalkStatus::UnresolvedUnitBox: return "unresolved_unit_box";
        }
        return "unknown";
    };

    std::ofstream ofs(out_json_path);
    verify_check(static_cast<bool>(ofs), "Failed opening " + out_json_path);
    ofs << std::fixed << std::setprecision(6);
    ofs << "{\n"
        << "  \"n\": " << sp.n << ",\n"
        << "  \"b_cap\": " << b_cap << ",\n"
        << "  \"d_max\": " << d_max << ",\n"
        << "  \"walk_seed\": " << walk_seed << ",\n"
        << "  \"threads_used\": " << threads_18 << ",\n"
        << "  \"peak_rss_mib\": " << get_peak_rss_mib() << ",\n"
        << "  \"census_sec\": " << census_sec << ",\n"
        << "  \"knuth_sec\": " << knuth_sec << ",\n"
        << "  \"census_roots\": [\n";
    for (uint32_t i = 0; i < n_sel; ++i) {
        const auto& r = cen_results[i];
        ofs << "    {\"root_idx\":" << r.root_idx
            << ",\"decile\":" << selected[i].decile
            << ",\"closed\":" << (r.closed ? "true" : "false")
            << ",\"hit_w1\":" << (r.hit_w1 ? "true" : "false")
            << ",\"leaves_or_lb\":" << r.leaves_or_lb
            << ",\"max_depth\":" << r.counts.max_depth
            << ",\"counts\":{\"interval\":" << r.counts.interval
            << ",\"cone\":" << r.counts.cone
            << ",\"dual\":" << r.counts.dual
            << ",\"local\":" << r.counts.local
            << ",\"split\":" << r.counts.split << "}}"
            << (i + 1 < n_sel ? "," : "") << "\n";
    }
    ofs << "  ],\n  \"walks\": [\n";
    for (size_t w = 0; w < walks.size(); ++w) {
        const auto& wk = walks[w];
        ofs << "    {\"walk_id\":" << wk.walk_id
            << ",\"root_idx\":" << wk.root_idx
            << ",\"depth\":" << wk.depth
            << ",\"status\":\"" << status_str(wk.status) << "\"}"
            << (w + 1 < walks.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";
    return 0;
}

}  // namespace p103

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: phase0_cli <verify-n11|probe02|probe03-d0|probe03-run> [options]\n";
        return 2;
    }
    std::string subcmd = argv[1];
    try {
        if (subcmd == "verify-n11") {
            if (argc < 3) throw p103::VerifyError("verify-n11 requires <cert_path>");
            int nt = (argc >= 4) ? std::stoi(argv[3]) : 1;
            return p103::cmd_verify_n11_cert(argv[2], nt);
        }
        if (subcmd == "probe02") {
            std::string huang_path, n11_path, out_path;
            std::vector<std::pair<std::string, std::string>> tampers;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--huang-json" && i + 1 < argc) huang_path = argv[++i];
                else if (arg == "--n11-cert" && i + 1 < argc) n11_path = argv[++i];
                else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
                else if (arg == "--tamper" && i + 2 < argc) {
                    std::string tid = argv[++i];
                    std::string tp = argv[++i];
                    tampers.emplace_back(std::move(tid), std::move(tp));
                } else {
                    throw p103::VerifyError("Unknown/incomplete arg for probe02: " + arg);
                }
            }
            p103::verify_check(!huang_path.empty() && !n11_path.empty() && !out_path.empty(),
                               "probe02 requires --huang-json, --n11-cert, --out");
            return p103::cmd_probe02(huang_path, n11_path, tampers, out_path);
        }
        if (subcmd == "probe03-d0") {
            std::string spec_p, out_p;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--spec" && i + 1 < argc) spec_p = argv[++i];
                else if (arg == "--out" && i + 1 < argc) out_p = argv[++i];
                else throw p103::VerifyError("Unknown arg for probe03-d0: " + arg);
            }
            p103::verify_check(!spec_p.empty() && !out_p.empty(), "probe03-d0 requires --spec and --out");
            return p103::cmd_probe03_d0(spec_p, out_p);
        }
        if (subcmd == "probe03-run") {
            std::string spec_p, cen_p, out_p;
            uint64_t b_cap = 500;
            int n_walks = 5000;
            int d_max = 60;
            uint64_t walk_seed = 103122;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--spec" && i + 1 < argc) spec_p = argv[++i];
                else if (arg == "--census-in" && i + 1 < argc) cen_p = argv[++i];
                else if (arg == "--b-cap" && i + 1 < argc) b_cap = std::stoull(argv[++i]);
                else if (arg == "--n-walks" && i + 1 < argc) n_walks = std::stoi(argv[++i]);
                else if (arg == "--d-max" && i + 1 < argc) d_max = std::stoi(argv[++i]);
                else if (arg == "--walk-seed" && i + 1 < argc) walk_seed = std::stoull(argv[++i]);
                else if (arg == "--out" && i + 1 < argc) out_p = argv[++i];
                else throw p103::VerifyError("Unknown arg for probe03-run: " + arg);
            }
            p103::verify_check(!spec_p.empty() && !cen_p.empty() && !out_p.empty(),
                               "probe03-run requires --spec, --census-in, --out");
            return p103::cmd_probe03_run(spec_p, cen_p, b_cap, n_walks, d_max, walk_seed, out_p);
        }
        throw p103::VerifyError("Unknown subcommand: " + subcmd);
    } catch (const std::exception& ex) {
        std::cerr << "FATAL ERROR: " << ex.what() << "\n";
        return 1;
    }
}
