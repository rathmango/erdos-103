// Gate 0 Local 18-Core C++20 + OpenMP + Native HiGHS Feasibility Harness
// Project 103 (research/103-gpu) — Debate 009 / Decision 015 Gate 0 Pre-Spec-008 Checks
//
// Executes:
//   - Check 1: Exact full-orbit V_4 `min_lex` canonical root audit for n = 12 (k = 10)
//              and n = 10 (k = 8) on Grid B (4x8, U = 2^25, y_max = 7/8).
//   - Check 2: Full un-capped 18-core C++20 + HiGHS B&B closure of 100% canonical roots
//              for BOTH n = 12 (75,114 roots) and n = 10 (61,726 roots) at U = 2^25,
//              with independent Layer-1 replay, exact rational worst-case ||B - q_f*||_inf
//              measurement, and Huang A_n* non-exclusion verification.
//   - Check 3: 1-shot n = 13 4x9 (U = 9 * 2^25, L_13 = 9,184,044,689,683,951) Layer-1 B&B
//              depth-0 partition + 500-leaf census + Knuth walks on all 132,528 post-2-sweep
//              V_4-canonical roots, plus 24/24 Huang n = 13 placement non-exclusion check.
//
// All compiled binaries reside strictly under gitignored `scratch/gate0_n10_n13/`.

#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
#include <zlib.h>

#if defined(_OPENMP)
#include <omp.h>
#endif

#include "../cpp/highs_solver.hpp"
#include "../phase0/g1_int128_common.hpp"

namespace gate0 {

using Clock = std::chrono::steady_clock;
using p103::abs128;
using p103::add128;
using p103::BigInt;
using p103::BigRat;
using p103::BigUInt;
using p103::BoxState;
using p103::BudgetedRootResult;
using p103::CertNode;
using p103::CertOp;
using p103::ConeCert;
using p103::DEFAULT_U;
using p103::FarkasPair;
using p103::floor_midpoint;
using p103::get_peak_rss_mib;
using p103::GridEnumResult;
using p103::HighsFarkasSolver;
using p103::i128;
using p103::JsonArena;
using p103::KnuthWalkResult;
using p103::LocalCert;
using p103::LocalFrame;
using p103::MAX_N;
using p103::mul128;
using p103::OrientationTpl;
using p103::possible_box;
using p103::ProofTreeArena;
using p103::propagate_exact;
using p103::PtBox;
using p103::RatBox;
using p103::Seg;
using p103::SplitChoice;
using p103::sub128;
using p103::TreeCounts;
using p103::u128;
using p103::verify_arena_tree_for_root;
using p103::verify_check;
using p103::VerifyError;

inline double elapsed_sec(Clock::time_point t0, Clock::time_point t1) {
    return std::chrono::duration<double>(t1 - t0).count();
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

inline std::string read_file_bytes(const std::string& path) {
    gzFile gz = gzopen(path.c_str(), "rb");
    verify_check(gz != nullptr, "Failed to open input file: " + path);
    std::string out;
    std::array<char, 65536> buf{};
    while (true) {
        int n = gzread(gz, buf.data(), static_cast<unsigned int>(buf.size()));
        if (n < 0) {
            int errnum = 0;
            const char* msg = gzerror(gz, &errnum);
            std::string emsg = msg ? msg : "gzread error";
            gzclose(gz);
            throw VerifyError("Decompression failed on " + path + ": " + emsg);
        }
        if (n == 0) break;
        out.append(buf.data(), static_cast<size_t>(n));
    }
    verify_check(gzclose(gz) == Z_OK, "gzclose failed on " + path);
    return out;
}

// Safe exact floor/ceil of BigRat to int64_t (handles full 64-bit unsigned limbs cleanly)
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

inline Seg ratbox_to_outer_int_seg(const RatBox& rb) {
    return Seg{floor_bigrat_i64(rb.lo), ceil_bigrat_i64(rb.hi)};
}

inline double bigrat_to_double_approx(const BigRat& q) {
    if (q.is_zero()) return 0.0;
    // Scale by 10^18 and divide for accurate 53-bit IEEE-754 double conversion
    BigUInt scale = BigUInt::pow10(18);
    BigUInt scaled_num = BigUInt::mul(q.num.mag, scale);
    auto [quo, rem] = BigUInt::divmod(scaled_num, q.den);
    if (!rem.is_zero()) {
        // Round outward (away from zero) by 1 unit of 10^-18
        quo.mul_small_add(1, 1);
    }
    double val = 0.0;
    double base = 1.0;
    for (uint32_t limb : quo.limbs) {
        val += static_cast<double>(limb) * base;
        base *= 4294967296.0;
    }
    val /= 1e18;
    return (q.num.sign < 0) ? (-val) : val;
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
    int frames_tested = 0;
    int orientations_tested = 0;
    int total_canonical_walks = 0;
    int total_local_terminal_branches = 0;
    int false_exclusions = 0;
};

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
    const i128 U2_128 = mul128(U, U);
    verify_check(U2_128 <= static_cast<i128>(INT64_MAX), "U^2 exceeds int64_t");
    const int64_t U2 = static_cast<int64_t>(U2_128);
    const RatBox u_rb{BigRat(U)};
    const RatBox one_rb{BigRat(1)};

    StressWalkSummary sum{};
    sum.frames_tested = static_cast<int>(diam_frames.size());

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
                ++sum.orientations_tested;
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

// ---------------------------------------------------------------------------
// Check 1: Independent Full-Orbit V_4 `min_lex` Canonical Root Audit (n=12, n=10)
// ---------------------------------------------------------------------------

struct Check1SizeAudit {
    int n = 0;
    int k_free = 0;
    int64_t U = 0;
    int64_t lo = 0;
    int valid_cells = 0;
    int incompat_pairs = 0;
    uint64_t total_compatible_k_subsets = 0;
    uint64_t min_lex_canonical_count = 0;
    uint64_t probe03_canonical_count = 0;
    bool exact_count_match_probe03 = false;
    bool exact_set_and_order_equality_probe03 = false;
    uint64_t symmetric_diff_vs_probe03 = 0;
    uint64_t orbit_size_1 = 0;
    uint64_t orbit_size_2 = 0;
    uint64_t orbit_size_4 = 0;
    bool burnside_partition_verified = false;
    uint64_t canonical_with_ucnt_gt_half = 0;
    uint64_t canonical_with_ucnt_eq_half = 0;
    uint64_t canonical_with_ucnt_lt_half = 0;
    uint64_t naive_mode1_ucnt_ge_half_count = 0;
    uint64_t naive_strict_ucnt_gt_half_count = 0;
    uint64_t naive_mode1_overcount_on_ucnt_ties = 0;
    uint64_t naive_strict_undercount_on_ucnt_ties = 0;
    uint64_t fnv1a64_canonical_cid_tuples = 0;
    double elapsed_sec = 0.0;
};

inline Check1SizeAudit run_check1_for_size(int n, int64_t U, int64_t lo, uint64_t expected_probe03) {
    auto t0 = Clock::now();
    Check1SizeAudit out{};
    out.n = n;
    out.k_free = n - 2;
    out.U = U;
    out.lo = lo;

    const int nx = 4;
    const int ny = 8;
    const int64_t U2 = U * U;
    const int64_t dx = U / 4;
    const int64_t dy = (7 * U) / 32;
    const int64_t ymax = (7 * U) / 8;

    const PtBox end0{Seg{0, 0}, Seg{0, 0}};
    const PtBox end1{Seg{U, U}, Seg{0, 0}};

    // Raw 32 cells indexed by cid = 8 * ix + iy in 0..31
    std::array<PtBox, 32> raw_cells{};
    for (int ix = 0; ix < nx; ++ix) {
        for (int iy = 0; iy < ny; ++iy) {
            int cid = ny * ix + iy;
            raw_cells[cid] = PtBox{
                Seg{ix * dx, (ix + 1) * dx},
                Seg{-ymax + iy * dy, -ymax + (iy + 1) * dy}
            };
        }
    }

    uint32_t valid_mask = 0U;
    std::vector<int> valid_cids;
    for (int cid = 0; cid < 32; ++cid) {
        if (possible_box(raw_cells[cid], end0, lo, U2) &&
            possible_box(raw_cells[cid], end1, lo, U2)) {
            valid_mask |= (1U << cid);
            valid_cids.push_back(cid);
        }
    }
    out.valid_cells = static_cast<int>(valid_cids.size());

    std::array<uint32_t, 32> compat_cid{};
    int incompat = 0;
    for (size_t a = 0; a < valid_cids.size(); ++a) {
        for (size_t b = a + 1; b < valid_cids.size(); ++b) {
            int ca = valid_cids[a];
            int cb = valid_cids[b];
            if (possible_box(raw_cells[ca], raw_cells[cb], lo, U2)) {
                compat_cid[ca] |= (1U << cb);
                compat_cid[cb] |= (1U << ca);
            } else {
                ++incompat;
            }
        }
    }
    out.incompat_pairs = incompat;

    // Exact V_4 reflections directly on raw cell IDs cid in 0..31
    std::array<int, 32> sigma_x{}, sigma_y{}, sigma_xy{};
    for (int cid = 0; cid < 32; ++cid) {
        int ix = cid / ny;
        int iy = cid % ny;
        sigma_x[cid] = ny * ((nx - 1) - ix) + iy;
        sigma_y[cid] = ny * ix + ((ny - 1) - iy);
        sigma_xy[cid] = ny * ((nx - 1) - ix) + ((ny - 1) - iy);
    }

    const int k = out.k_free;
    const int half_k = k / 2;
    verify_check((k % 2) == 0, "Check 1 targets even k_free");

    using CidTuple = std::vector<int>;
    std::vector<CidTuple> min_lex_roots;
    min_lex_roots.reserve(80000);

    CidTuple cur(k, 0);
    auto transform_and_sort = [&](const CidTuple& s, const std::array<int, 32>& perm) -> CidTuple {
        CidTuple t(k);
        for (int i = 0; i < k; ++i) t[i] = perm[s[i]];
        std::sort(t.begin(), t.end());
        return t;
    };

    auto dfs = [&](auto& self, int depth, uint32_t avail) -> void {
        const int need = k - depth;
        if (need == 0) {
            ++out.total_compatible_k_subsets;
            // `cur` is already strictly sorted in ascending cid order!
            CidTuple sx = transform_and_sort(cur, sigma_x);
            CidTuple sy = transform_and_sort(cur, sigma_y);
            CidTuple sxy = transform_and_sort(cur, sigma_xy);

            int ucnt = 0;
            for (int cid : cur) {
                if ((cid % ny) >= (ny / 2)) ++ucnt;
            }
            if (ucnt >= half_k && cur <= sx) {
                ++out.naive_mode1_ucnt_ge_half_count;
            }
            if (ucnt > half_k && cur <= sx) {
                ++out.naive_strict_ucnt_gt_half_count;
            }

            if (cur <= sx && cur <= sy && cur <= sxy) {
                ++out.min_lex_canonical_count;
                int stab = 1;
                if (sx == cur) ++stab;
                if (sy == cur) ++stab;
                if (sxy == cur) ++stab;
                int orb = 4 / stab;
                if (orb == 1) ++out.orbit_size_1;
                else if (orb == 2) ++out.orbit_size_2;
                else ++out.orbit_size_4;

                if (ucnt > half_k) ++out.canonical_with_ucnt_gt_half;
                else if (ucnt == half_k) ++out.canonical_with_ucnt_eq_half;
                else ++out.canonical_with_ucnt_lt_half;

                min_lex_roots.push_back(cur);
            }
            return;
        }
        uint32_t tmp = avail;
        while (__builtin_popcount(tmp) >= need) {
            int cid = __builtin_ctz(tmp);
            tmp &= (tmp - 1U);
            uint32_t nxt = tmp & compat_cid[cid];
            if (__builtin_popcount(nxt) >= need - 1) {
                cur[depth] = cid;
                self(self, depth + 1, nxt);
            }
        }
    };

    dfs(dfs, 0, valid_mask);

    out.burnside_partition_verified =
        (out.orbit_size_1 * 1ULL + out.orbit_size_2 * 2ULL + out.orbit_size_4 * 4ULL ==
         out.total_compatible_k_subsets);
    verify_check(out.burnside_partition_verified, "Check 1 Burnside orbit partition failed");

    // Compare against Probe 0.3's `p103::enumerate_canonical_roots(n, U, lo, 2)`
    GridEnumResult gr_p03 = p103::enumerate_canonical_roots(n, U, lo, 2);
    out.probe03_canonical_count = gr_p03.roots.size();
    verify_check(out.probe03_canonical_count == expected_probe03,
                 "Probe 0.3 root count != expected reference");

    // Extract cid tuples from Probe 0.3's BoxState vector by matching cell coordinates back to cid 0..31
    std::vector<CidTuple> p03_tuples;
    p03_tuples.reserve(gr_p03.roots.size());
    for (const BoxState& bs : gr_p03.roots) {
        CidTuple tup(k, -1);
        for (int i = 0; i < k; ++i) {
            const PtBox& pb = bs.pts[i + 2];
            int found_cid = -1;
            for (int cid = 0; cid < 32; ++cid) {
                if (raw_cells[cid] == pb) {
                    found_cid = cid;
                    break;
                }
            }
            verify_check(found_cid >= 0, "Failed to map Probe 0.3 root box to Grid B cid");
            tup[i] = found_cid;
        }
        p03_tuples.push_back(std::move(tup));
    }

    out.exact_count_match_probe03 = (out.min_lex_canonical_count == out.probe03_canonical_count);
    out.exact_set_and_order_equality_probe03 = (min_lex_roots == p03_tuples);

    // Also compute exact set symmetric difference (0 when equal)
    std::vector<CidTuple> s_a = min_lex_roots;
    std::vector<CidTuple> s_b = p03_tuples;
    std::sort(s_a.begin(), s_a.end());
    std::sort(s_b.begin(), s_b.end());
    std::vector<CidTuple> sym_diff;
    std::set_symmetric_difference(
        s_a.begin(), s_a.end(), s_b.begin(), s_b.end(), std::back_inserter(sym_diff)
    );
    out.symmetric_diff_vs_probe03 = sym_diff.size();
    verify_check(out.exact_set_and_order_equality_probe03 && out.symmetric_diff_vs_probe03 == 0,
                 "Check 1 canonical root set differed from Probe 0.3!");

    out.naive_mode1_overcount_on_ucnt_ties =
        out.naive_mode1_ucnt_ge_half_count - out.min_lex_canonical_count;
    out.naive_strict_undercount_on_ucnt_ties =
        out.min_lex_canonical_count - out.naive_strict_ucnt_gt_half_count;

    // Deterministic 64-bit FNV-1a digest over all canonical cid tuples for Python cross-check
    uint64_t h = 14695981039346656037ULL;
    for (const auto& tup : min_lex_roots) {
        for (int cid : tup) {
            h ^= static_cast<uint64_t>(static_cast<uint8_t>(cid));
            h *= 1099511628211ULL;
        }
        h ^= 0xFFULL;
        h *= 1099511628211ULL;
    }
    out.fnv1a64_canonical_cid_tuples = h;
    out.elapsed_sec = elapsed_sec(t0, Clock::now());
    return out;
}

int cmd_check1(const std::string& out_path) {
    constexpr int64_t U = DEFAULT_U;
    constexpr int64_t L12 = 133020603725856LL;
    constexpr int64_t L10 = 145965703161741LL;

    Check1SizeAudit a12 = run_check1_for_size(12, U, L12, 75114ULL);
    Check1SizeAudit a10 = run_check1_for_size(10, U, L10, 61726ULL);

    auto write_one = [&](std::ostream& os, const Check1SizeAudit& a) {
        os << "{\n"
           << "    \"n\": " << a.n << ",\n"
           << "    \"k_free\": " << a.k_free << ",\n"
           << "    \"U\": " << a.U << ",\n"
           << "    \"lo_lower_squared_grid\": " << a.lo << ",\n"
           << "    \"valid_cells\": " << a.valid_cells << ",\n"
           << "    \"incompat_pairs\": " << a.incompat_pairs << ",\n"
           << "    \"total_compatible_k_subsets\": " << a.total_compatible_k_subsets << ",\n"
           << "    \"R_min_lex_count\": " << a.min_lex_canonical_count << ",\n"
           << "    \"probe03_canonical_count\": " << a.probe03_canonical_count << ",\n"
           << "    \"exact_count_match_probe03\": " << (a.exact_count_match_probe03 ? "true" : "false") << ",\n"
           << "    \"exact_set_and_order_equality_probe03\": " << (a.exact_set_and_order_equality_probe03 ? "true" : "false") << ",\n"
           << "    \"symmetric_difference_vs_probe03\": " << a.symmetric_diff_vs_probe03 << ",\n"
           << "    \"v4_orbits\": {\n"
           << "      \"size_1\": " << a.orbit_size_1 << ",\n"
           << "      \"size_2\": " << a.orbit_size_2 << ",\n"
           << "      \"size_4\": " << a.orbit_size_4 << ",\n"
           << "      \"burnside_verified\": " << (a.burnside_partition_verified ? "true" : "false") << "\n"
           << "    },\n"
           << "    \"ucnt_tie_analysis\": {\n"
           << "      \"half_k\": " << (a.k_free / 2) << ",\n"
           << "      \"canonical_ucnt_gt_half\": " << a.canonical_with_ucnt_gt_half << ",\n"
           << "      \"canonical_ucnt_eq_half\": " << a.canonical_with_ucnt_eq_half << ",\n"
           << "      \"canonical_ucnt_lt_half\": " << a.canonical_with_ucnt_lt_half << ",\n"
           << "      \"naive_mode1_ucnt_ge_half_count\": " << a.naive_mode1_ucnt_ge_half_count << ",\n"
           << "      \"naive_mode1_overcount_on_ties\": " << a.naive_mode1_overcount_on_ucnt_ties << ",\n"
           << "      \"naive_strict_ucnt_gt_half_count\": " << a.naive_strict_ucnt_gt_half_count << ",\n"
           << "      \"naive_strict_undercount_on_ties\": " << a.naive_strict_undercount_on_ucnt_ties << "\n"
           << "    },\n"
           << "    \"fnv1a64_cid_tuples_hex\": \"" << [&]() {
                  std::ostringstream hs;
                  hs << "0x" << std::hex << std::setw(16) << std::setfill('0') << a.fnv1a64_canonical_cid_tuples;
                  return hs.str();
              }() << "\",\n"
           << "    \"elapsed_sec\": " << a.elapsed_sec << "\n"
           << "  }";
    };

    std::ofstream ofs(out_path);
    verify_check(static_cast<bool>(ofs), "Failed to open output: " + out_path);
    ofs << std::fixed << std::setprecision(6);
    ofs << "{\n  \"n12\": ";
    write_one(ofs, a12);
    ofs << ",\n  \"n10\": ";
    write_one(ofs, a10);
    ofs << "\n}\n";
    return 0;
}

// ---------------------------------------------------------------------------
// Spec Loader with Interval-Tolerant (`qf in {8, 2, 0}`) Pure-Integer Lemma 3.1 Verification
// ---------------------------------------------------------------------------

struct Gate0SpecInput {
    int n = 0;
    int n_core = 0;
    int64_t U = 0;
    int64_t lo = 0;
    double stopping_R_nominal = 0.0;
    int64_t stopping_radius_grid = 0;
    std::vector<std::pair<int, int>> unit_edges;
    std::vector<std::pair<int, int>> diam_edges;
    std::vector<LocalFrame> frames;  // frames[f].radius == stopping_radius_grid (or min(stop, cert))
    std::vector<int64_t> radius_cert_qf820_grid;
    std::vector<int64_t> radius_cert_qf8_grid;
    RatBox z_box;
    std::vector<std::pair<RatBox, RatBox>> cart_boxes;
};

inline Gate0SpecInput load_and_verify_gate0_spec(const std::string& spec_json_path) {
    JsonArena ja;
    ja.parse(read_file_bytes(spec_json_path));
    uint32_t root = ja.root;
    Gate0SpecInput out;
    int64_t n64 = ja.as_int64(ja.req_key(root, "n"));
    int64_t nc64 = ja.as_int64(ja.req_key(root, "n_core"));
    verify_check(3 <= n64 && n64 <= MAX_N && nc64 == n64, "Gate 0 spec n/n_core out of range");
    out.n = static_cast<int>(n64);
    out.n_core = static_cast<int>(nc64);
    out.U = ja.as_int64(ja.req_key(root, "grid_U"));
    out.lo = ja.as_int64(ja.req_key(root, "lower_squared_grid"));
    verify_check(out.U > 0 && mul128(out.U, out.U) <= static_cast<i128>(INT64_MAX),
                 "Gate 0 grid_U^2 must fit in checked int64_t");
    verify_check(out.lo > 0 && out.lo < INT64_MAX, "Gate 0 lo out of range");

    out.stopping_radius_grid = ja.as_int64(ja.req_key(root, "stopping_radius_grid"));
    out.stopping_R_nominal = static_cast<double>(out.stopping_radius_grid) / static_cast<double>(out.U);

    auto parse_edges = [&](std::string_view key) {
        uint32_t arr = ja.req_key(root, key);
        std::vector<std::pair<int, int>> res;
        for (uint32_t i = 0; i < ja.arr_size(arr); ++i) {
            uint32_t e = ja.arr_elem(arr, i);
            verify_check(ja.arr_size(e) == 2, "edge pair len != 2");
            int64_t u64 = ja.as_int64(ja.arr_elem(e, 0));
            int64_t v64 = ja.as_int64(ja.arr_elem(e, 1));
            verify_check(0 <= u64 && u64 < v64 && v64 < out.n_core, "edge index out of range");
            res.emplace_back(static_cast<int>(u64), static_cast<int>(v64));
        }
        return res;
    };
    out.unit_edges = parse_edges("unit_edges");
    out.diam_edges = parse_edges("diam_edges");

    uint32_t zb = ja.req_key(root, "z_bracket");
    BigRat z_lo = BigRat::from_str(ja.as_str(ja.arr_elem(zb, 0)));
    BigRat z_hi = BigRat::from_str(ja.as_str(ja.arr_elem(zb, 1)));
    const int64_t U2 = static_cast<int64_t>(mul128(out.U, out.U));
    BigRat u2_rat(U2);
    verify_check(z_lo < z_hi &&
                 BigRat(out.lo) * z_hi <= u2_rat &&
                 BigRat(out.lo + 1) * z_lo > u2_rat,
                 "Gate 0 exact L_n = floor(U^2 / z_n*) bracket check failed");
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

    uint32_t frames_arr = ja.req_key(root, "local_frames");
    const uint32_t n_frames = ja.arr_size(frames_arr);
    verify_check(n_frames == out.diam_edges.size(), "frame count != diam_edges count");

    for (uint32_t fi = 0; fi < n_frames; ++fi) {
        uint32_t f_obj = ja.arr_elem(frames_arr, fi);
        uint32_t anc_id = ja.req_key(f_obj, "anchor");
        int a = static_cast<int>(ja.as_int64(ja.arr_elem(anc_id, 0)));
        int b = static_cast<int>(ja.as_int64(ja.arr_elem(anc_id, 1)));
        verify_check(std::make_pair(a, b) == out.diam_edges[fi], "frame anchor mismatch");

        LocalFrame lf;
        lf.anchor_a = a;
        lf.anchor_b = b;
        lf.n_core = out.n_core;
        lf.centers.resize(out.n_core);
        uint32_t c_arr = ja.req_key(f_obj, "centers");
        verify_check(ja.arr_size(c_arr) == static_cast<uint32_t>(out.n_core), "centers count mismatch");
        for (int i = 0; i < out.n_core; ++i) {
            uint32_t ci = ja.arr_elem(c_arr, static_cast<uint32_t>(i));
            lf.centers[i][0] = ja.as_int64(ja.arr_elem(ci, 0));
            lf.centers[i][1] = ja.as_int64(ja.arr_elem(ci, 1));
        }
        verify_check(lf.centers[a][0] == 0 && lf.centers[a][1] == 0 &&
                     lf.centers[b][0] == out.U && lf.centers[b][1] == 0,
                     "frame anchor centers != (0,0), (U,0)");

        // Exact rational +-1 center enclosure check
        RatBox vx = out.cart_boxes[b].first - out.cart_boxes[a].first;
        RatBox vy = out.cart_boxes[b].second - out.cart_boxes[a].second;
        RatBox u_box{BigRat(out.U)};
        for (int i = 0; i < out.n_core; ++i) {
            RatBox dx = out.cart_boxes[i].first - out.cart_boxes[a].first;
            RatBox dy = out.cart_boxes[i].second - out.cart_boxes[a].second;
            RatBox nx = ((dx * vx + dy * vy) / out.z_box) * u_box;
            RatBox ny = ((dy * vx - dx * vy) / out.z_box) * u_box;
            verify_check(nx.inside(BigRat(BigInt(lf.centers[i][0]) - BigInt(1), BigUInt(1)),
                                   BigRat(BigInt(lf.centers[i][0]) + BigInt(1), BigUInt(1))),
                         "frame x center out of +-1 exact enclosure");
            verify_check(ny.inside(BigRat(BigInt(lf.centers[i][1]) - BigInt(1), BigUInt(1)),
                                   BigRat(BigInt(lf.centers[i][1]) + BigInt(1), BigUInt(1))),
                         "frame y center out of +-1 exact enclosure");
        }

        int64_t r_stop = ja.as_int64(ja.req_key(f_obj, "radius_stop"));
        int64_t r_cert_820 = ja.as_int64(ja.req_key(f_obj, "radius_cert_qf820"));
        int64_t r_cert_8 = ja.as_int64(ja.req_key(f_obj, "radius_cert_qf8"));
        lf.weight_scale = ja.as_int64(ja.req_key(f_obj, "weight_scale"));
        verify_check(1 < r_stop && r_stop <= r_cert_820 && r_cert_820 <= out.U && lf.weight_scale > 0,
                     "stopping radius exceeds certified qf in {8,2,0} Lemma 3.1 radius!");
        lf.radius = r_stop;

        std::vector<int> moving;
        for (int j = 0; j < out.n_core; ++j) {
            if (j != a && j != b) moving.push_back(j);
        }
        struct SignedEdge { int i, j, sgn, qf; };
        std::vector<SignedEdge> edges;
        auto edge_qf = [&](int ei, int ej) -> int {
            bool i_anc = (ei == a || ei == b);
            bool j_anc = (ej == a || ej == b);
            if (i_anc && j_anc) return 0;
            if (i_anc || j_anc) return 2;
            return 8;
        };
        for (auto [ei, ej] : out.unit_edges) edges.push_back({ei, ej, -1, edge_qf(ei, ej)});
        for (auto [ei, ej] : out.diam_edges) {
            if (!(ei == a && ej == b)) edges.push_back({ei, ej, 1, edge_qf(ei, ej)});
        }

        const int dim = 2 * static_cast<int>(moving.size());
        uint32_t w_arr = ja.req_key(f_obj, "weights");
        verify_check(ja.arr_size(w_arr) == static_cast<uint32_t>(2 * dim), "weights row count mismatch");
        lf.weights.resize(2 * dim);
        const i128 u_unit = mul128(static_cast<i128>(out.U), static_cast<i128>(lf.weight_scale));

        for (int k = 0; k < 2 * dim; ++k) {
            uint32_t wk_id = ja.arr_elem(w_arr, static_cast<uint32_t>(k));
            verify_check(ja.arr_size(wk_id) == edges.size(), "weight vector len != active edges");
            lf.weights[k].resize(edges.size());
            i128 sw_all = 0;
            i128 qf_sw = 0;
            for (size_t e = 0; e < edges.size(); ++e) {
                int64_t wv = ja.as_int64(ja.arr_elem(wk_id, static_cast<uint32_t>(e)));
                verify_check(wv >= 0, "negative local multiplier");
                lf.weights[k][e] = wv;
                sw_all = add128(sw_all, static_cast<i128>(wv));
                qf_sw = add128(qf_sw, mul128(static_cast<i128>(edges[e].qf), static_cast<i128>(wv)));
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
            // Verify BOTH interval-tolerant qf in {8, 2, 0} radius AND uniform qf = 8 radius in checked __int128!
            i128 err_820 = mul128(static_cast<i128>(2) + static_cast<i128>(r_cert_820), qf_sw);
            verify_check(add128(residual, err_820) < u_unit,
                         "Interval-tolerant (qf in {8,2,0}) Lemma 3.1 pure-integer radius check failed");
            i128 err_8 = mul128(static_cast<i128>(16) + mul128(8, static_cast<i128>(r_cert_8)), sw_all);
            verify_check(add128(residual, err_8) < u_unit,
                         "Uniform (qf = 8) Lemma 3.1 pure-integer radius check failed");
        }

        out.radius_cert_qf820_grid.push_back(r_cert_820);
        out.radius_cert_qf8_grid.push_back(r_cert_8);
        out.frames.push_back(std::move(lf));
    }
    return out;
}

// ---------------------------------------------------------------------------
// Check 2: Full Un-Capped 18-Core B&B Closure of n = 12 & n = 10 at U = 2^25
// ---------------------------------------------------------------------------

struct LocalLeafRecord {
    int root_idx = 0;
    int depth = 0;
    int f_idx = 0;
    int sx = 0;
    int sy = 0;
    int n_core = 0;
    std::array<int64_t, MAX_N> core_to_slot{};
    BoxState box{};
};

struct RootClosureOutcome {
    bool capped = false;
    uint64_t unresolved_unit_boxes = 0;
    int64_t min_split_width = INT64_MAX;
};

// Non-throwing high-cap iterative B&B builder so `n_capped_roots` and `n_unresolved_unit_boxes`
// are measured explicitly (expected 0 and 0!).
inline RootClosureOutcome build_cert_tree_highcap(
    int root_idx,
    const BoxState& root_box,
    int64_t lo,
    int64_t U,
    int64_t U2,
    const std::vector<LocalFrame>& frames,
    const std::vector<OrientationTpl>& orients,
    uint64_t b_cap,
    HighsFarkasSolver& lp_solver,
    ProofTreeArena& arena,
    TreeCounts& counts,
    uint64_t& n_lp_infeas_attempts,
    uint64_t& n_exact_int_verified,
    std::vector<LocalLeafRecord>& out_local_leaves
) {
    arena.nodes.clear();
    arena.farkas_pool.clear();
    counts = TreeCounts{};
    RootClosureOutcome out{};
    std::vector<FarkasPair> fcert;

    struct Pending {
        BoxState box;
        int depth;
        uint32_t parent_id;
        bool is_left;
    };
    std::vector<Pending> stack;
    stack.reserve(256);
    stack.push_back(Pending{root_box, 0, UINT32_MAX, false});

    auto attach = [&](uint32_t parent_id, bool is_left, uint32_t child_id) {
        if (parent_id == UINT32_MAX) {
            arena.root_id = child_id;
        } else if (is_left) {
            arena.nodes[parent_id].sub0 = child_id;
        } else {
            arena.nodes[parent_id].sub1 = child_id;
        }
    };

    while (!stack.empty()) {
        if (counts.total_leaves() + stack.size() > b_cap) {
            out.capped = true;
            return out;
        }
        Pending cur = stack.back();
        stack.pop_back();
        if (cur.depth > counts.max_depth) counts.max_depth = cur.depth;

        BoxState bs;
        if (!propagate_exact(cur.box, lo, U2, bs)) {
            ++counts.interval;
            uint32_t id = static_cast<uint32_t>(arena.nodes.size());
            CertNode nd{};
            nd.op = CertOp::Interval;
            arena.nodes.push_back(nd);
            attach(cur.parent_id, cur.is_left, id);
            continue;
        }

        LocalCert lcert;
        if (p103::try_match_local(bs, frames, orients, U, lcert)) {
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
            attach(cur.parent_id, cur.is_left, id);

            out_local_leaves.push_back(LocalLeafRecord{
                root_idx, cur.depth, lcert.f_idx, lcert.sx, lcert.sy,
                lcert.n_core, lcert.core_to_slot, bs
            });
            continue;
        }

        ConeCert ccert;
        if (p103::try_cone_prune(bs, U, U2, ccert)) {
            ++counts.cone;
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
            attach(cur.parent_id, cur.is_left, id);
            continue;
        }

        SplitChoice sp = p103::choose_split_box(bs, orients, /*enable_rattler_freeze=*/false);
        if (sp.width < out.min_split_width) out.min_split_width = sp.width;
        if (sp.width <= 1) {
            ++out.unresolved_unit_boxes;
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

        ++counts.split;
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
    return out;
}

inline void run_check2_for_spec(const Gate0SpecInput& sp, uint64_t b_cap, std::ostream& os) {
#if defined(_OPENMP)
    const int threads_18 = std::min(18, omp_get_max_threads());
#else
    const int threads_18 = 1;
#endif
    const int64_t U = sp.U;
    const int64_t U2 = static_cast<int64_t>(mul128(U, U));
    const auto orients = p103::build_orientations(sp.frames, U);

    auto t_all0 = Clock::now();
    auto t_enum0 = Clock::now();
    GridEnumResult gr = p103::enumerate_canonical_roots(sp.n, U, sp.lo, 2);
    double enum_sec = elapsed_sec(t_enum0, Clock::now());
    const size_t nr = gr.roots.size();
    if (sp.n == 12) verify_check(nr == 75114, "n=12 roots != 75,114");
    if (sp.n == 10) verify_check(nr == 61726, "n=10 roots != 61,726");

    std::vector<ProofTreeArena> arenas(nr);
    std::vector<uint64_t> root_leaf_counts(nr, 0);
    std::vector<int> root_max_depths(nr, 0);
    TreeCounts prod_counts{};
    uint64_t lp_inf = 0, lp_ver = 0;
    uint64_t n_capped_roots = 0;
    uint64_t n_unresolved_unit_boxes = 0;
    int64_t min_split_width_all = INT64_MAX;
    std::vector<LocalLeafRecord> all_local_leaves;

    auto t_prod0 = Clock::now();
    std::vector<std::pair<int64_t, size_t>> non_d0;

    #pragma omp parallel num_threads(threads_18)
    {
        std::vector<std::pair<int64_t, size_t>> loc_todo;
        uint64_t loc_d0_iv = 0;
        #pragma omp for schedule(static, 256)
        for (size_t i = 0; i < nr; ++i) {
            BoxState bs;
            if (!propagate_exact(gr.roots[i], sp.lo, U2, bs)) {
                arenas[i].nodes.push_back(CertNode{CertOp::Interval});
                arenas[i].root_id = 0;
                root_leaf_counts[i] = 1;
                root_max_depths[i] = 0;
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
        uint64_t l_capped = 0, l_unit = 0;
        int64_t l_min_w = INT64_MAX;
        std::vector<LocalLeafRecord> loc_leaves;

        #pragma omp for schedule(dynamic, 1)
        for (size_t idx = 0; idx < non_d0.size(); ++idx) {
            size_t r_idx = non_d0[idx].second;
            TreeCounts rc{};
            RootClosureOutcome out = build_cert_tree_highcap(
                static_cast<int>(r_idx), gr.roots[r_idx], sp.lo, U, U2,
                sp.frames, orients, b_cap, lp_solver,
                arenas[r_idx], rc, l_inf, l_ver, loc_leaves
            );
            if (out.capped) ++l_capped;
            l_unit += out.unresolved_unit_boxes;
            if (out.min_split_width < l_min_w) l_min_w = out.min_split_width;
            root_leaf_counts[r_idx] = rc.total_leaves();
            root_max_depths[r_idx] = rc.max_depth;
            loc_tc.add(rc);
        }

        #pragma omp critical
        {
            prod_counts.add(loc_tc);
            lp_inf += l_inf;
            lp_ver += l_ver;
            n_capped_roots += l_capped;
            n_unresolved_unit_boxes += l_unit;
            if (l_min_w < min_split_width_all) min_split_width_all = l_min_w;
            all_local_leaves.insert(all_local_leaves.end(), loc_leaves.begin(), loc_leaves.end());
        }
    }
    double prod_sec = elapsed_sec(t_prod0, Clock::now());

    verify_check(n_capped_roots == 0, "Check 2 root exceeded b_cap!");
    verify_check(n_unresolved_unit_boxes == 0, "Check 2 encountered unresolved unit box at U = 2^25!");
    verify_check(prod_counts.total_leaves() == nr + prod_counts.split,
                 "Check 2 partition identity failed (total_leaves != n_roots + total_splits)");

    // Independent 18-core Layer-1 replay verification across 100% of roots
    TreeCounts rep_counts{};
    auto t_rep0 = Clock::now();
    #pragma omp parallel num_threads(threads_18)
    {
        TreeCounts loc_rc{};
        #pragma omp for schedule(dynamic, 64)
        for (size_t i = 0; i < nr; ++i) {
            TreeCounts c = verify_arena_tree_for_root(
                gr.roots[i], arenas[i], sp.frames, sp.lo, U, U2
            );
            loc_rc.add(c);
        }
        #pragma omp critical
        {
            rep_counts.add(loc_rc);
        }
    }
    double rep_sec = elapsed_sec(t_rep0, Clock::now());
    verify_check(rep_counts.total_leaves() == prod_counts.total_leaves() &&
                 rep_counts.interval == prod_counts.interval &&
                 rep_counts.cone == prod_counts.cone &&
                 rep_counts.dual == prod_counts.dual &&
                 rep_counts.local == prod_counts.local &&
                 rep_counts.split == prod_counts.split &&
                 rep_counts.max_depth == prod_counts.max_depth,
                 "Check 2 independent Layer-1 replay count mismatch");

    // Full-tree Huang A_n* non-exclusion stress test across all frames x 4 V_4 orientations
    StressWalkSummary stress = run_non_exclusion_stress_arena(
        sp.cart_boxes, sp.z_box, sp.diam_edges, U, sp.lo, gr.roots, arenas
    );
    verify_check(stress.false_exclusions == 0 &&
                 stress.total_canonical_walks >= static_cast<int>(sp.diam_edges.size()),
                 "Check 2 Huang A_n* non-exclusion check failed");

    // Exact outward rational worst-case max ||B - q_{f,g}^*||_inf across ALL local leaves!
    // Precompute exact normalized Q_{f, (sx, sy), k}^* rational boxes (in [0, 1] scale, i.e., divided by U)
    const size_t n_frames = sp.frames.size();
    const RatBox one_rb{BigRat(1)};
    // norm_q[fi][sx][sy][k] = (RatBox x_in_unit_scale, RatBox y_in_unit_scale)
    std::vector<std::array<std::array<std::vector<std::pair<RatBox, RatBox>>, 2>, 2>> norm_q(n_frames);
    for (size_t fi = 0; fi < n_frames; ++fi) {
        auto [a, b] = sp.diam_edges[fi];
        RatBox vx = sp.cart_boxes[b].first - sp.cart_boxes[a].first;
        RatBox vy = sp.cart_boxes[b].second - sp.cart_boxes[a].second;
        std::vector<std::pair<RatBox, RatBox>> base(sp.n_core);
        for (int k = 0; k < sp.n_core; ++k) {
            RatBox dx = sp.cart_boxes[k].first - sp.cart_boxes[a].first;
            RatBox dy = sp.cart_boxes[k].second - sp.cart_boxes[a].second;
            base[k] = {(dx * vx + dy * vy) / sp.z_box, (dy * vx - dx * vy) / sp.z_box};
        }
        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                norm_q[fi][sx][sy].resize(sp.n_core);
                for (int k = 0; k < sp.n_core; ++k) {
                    RatBox qx = sx ? (one_rb - base[k].first) : base[k].first;
                    RatBox qy = sy ? (-base[k].second) : base[k].second;
                    norm_q[fi][sx][sy][k] = {std::move(qx), std::move(qy)};
                }
            }
        }
    }

    // Sort local leaves deterministically by (root_idx, depth, f_idx, sx, sy)
    std::sort(all_local_leaves.begin(), all_local_leaves.end(), [](const LocalLeafRecord& a, const LocalLeafRecord& b) {
        if (a.root_idx != b.root_idx) return a.root_idx < b.root_idx;
        if (a.depth != b.depth) return a.depth < b.depth;
        if (a.f_idx != b.f_idx) return a.f_idx < b.f_idx;
        if (a.sx != b.sx) return a.sx < b.sx;
        return a.sy < b.sy;
    });

    std::vector<uint64_t> local_by_frame(n_frames, 0);
    std::set<std::tuple<int, int, int>> distinct_orients_hit;
    BigRat worst_linf_rat(0);
    double worst_ratio_vs_stop = 0.0;
    double worst_ratio_vs_cert_qf820 = 0.0;
    LocalLeafRecord worst_leaf{};
    BigUInt u_big(static_cast<uint64_t>(U));

    for (const auto& lr : all_local_leaves) {
        ++local_by_frame[static_cast<size_t>(lr.f_idx)];
        distinct_orients_hit.emplace(lr.f_idx, lr.sx, lr.sy);

        const auto& q_vec = norm_q[static_cast<size_t>(lr.f_idx)][lr.sx][lr.sy];
        BigRat leaf_sup(0);
        for (int k = 0; k < lr.n_core; ++k) {
            int slot = static_cast<int>(lr.core_to_slot[k]);
            const PtBox& pb = lr.box.pts[slot];
            BigRat bx_lo(BigInt(pb.x.lo), u_big);
            BigRat bx_hi(BigInt(pb.x.hi), u_big);
            BigRat by_lo(BigInt(pb.y.lo), u_big);
            BigRat by_hi(BigInt(pb.y.hi), u_big);

            const RatBox& qx = q_vec[k].first;
            const RatBox& qy = q_vec[k].second;

            auto abs_rat = [](const BigRat& r) -> BigRat {
                return (r.num.sign < 0) ? (-r) : r;
            };
            BigRat dx1 = abs_rat(bx_hi - qx.lo);
            BigRat dx2 = abs_rat(qx.hi - bx_lo);
            BigRat dy1 = abs_rat(by_hi - qy.lo);
            BigRat dy2 = abs_rat(qy.hi - by_lo);
            if (leaf_sup < dx1) leaf_sup = dx1;
            if (leaf_sup < dx2) leaf_sup = dx2;
            if (leaf_sup < dy1) leaf_sup = dy1;
            if (leaf_sup < dy2) leaf_sup = dy2;
        }
        double leaf_sup_d = bigrat_to_double_approx(leaf_sup);
        double r_stop_d = static_cast<double>(sp.frames[lr.f_idx].radius) / static_cast<double>(U);
        double r_cert_d = static_cast<double>(sp.radius_cert_qf820_grid[lr.f_idx]) / static_cast<double>(U);
        if (leaf_sup_d / r_stop_d > worst_ratio_vs_stop) worst_ratio_vs_stop = leaf_sup_d / r_stop_d;
        if (leaf_sup_d / r_cert_d > worst_ratio_vs_cert_qf820) worst_ratio_vs_cert_qf820 = leaf_sup_d / r_cert_d;

        if (worst_linf_rat < leaf_sup) {
            worst_linf_rat = leaf_sup;
            worst_leaf = lr;
        }
        // Strict mathematical verification: leaf_sup <= radius_stop / U < radius_cert_qf820 / U!
        BigRat stop_rat(BigInt(sp.frames[lr.f_idx].radius), u_big);
        verify_check(leaf_sup <= stop_rat, "Local leaf outward l_inf exceeded stopping radius!");
    }

    int distinct_frames_hit = 0;
    for (uint64_t c : local_by_frame) {
        if (c > 0) ++distinct_frames_hit;
    }

    // Top 10 roots by total leaves
    std::vector<size_t> order_by_leaves(nr);
    std::iota(order_by_leaves.begin(), order_by_leaves.end(), 0);
    std::partial_sort(
        order_by_leaves.begin(),
        order_by_leaves.begin() + std::min<size_t>(10, nr),
        order_by_leaves.end(),
        [&](size_t a, size_t b) {
            if (root_leaf_counts[a] != root_leaf_counts[b]) {
                return root_leaf_counts[a] > root_leaf_counts[b];
            }
            return a < b;
        }
    );
    uint64_t roots_gt_500_leaves = 0;
    for (uint64_t lc : root_leaf_counts) {
        if (lc > 500) ++roots_gt_500_leaves;
    }

    double total_wall_sec = elapsed_sec(t_all0, Clock::now());
    double worst_linf_d = bigrat_to_double_approx(worst_linf_rat);
    int64_t min_cert_820 = *std::min_element(sp.radius_cert_qf820_grid.begin(), sp.radius_cert_qf820_grid.end());
    int64_t min_cert_8 = *std::min_element(sp.radius_cert_qf8_grid.begin(), sp.radius_cert_qf8_grid.end());

    std::cerr << "[Gate 0 Check 2 n=" << sp.n << "] CLOSED 100% of " << nr << " roots! "
              << "leaves=" << prod_counts.total_leaves() << ", splits=" << prod_counts.split
              << ", max_depth=" << prod_counts.max_depth
              << ", capped=" << n_capped_roots << ", unit_boxes=" << n_unresolved_unit_boxes
              << ", local_leaves=" << prod_counts.local << " (" << distinct_frames_hit << "/" << n_frames << " frames)"
              << ", max||B-q*||_inf=" << std::scientific << worst_linf_d << std::fixed
              << ", prod=" << prod_sec << "s, rep=" << rep_sec << "s\n";

    os << "{\n"
       << "    \"n\": " << sp.n << ",\n"
       << "    \"grid_U\": " << U << ",\n"
       << "    \"lo_lower_squared_grid\": " << sp.lo << ",\n"
       << "    \"threads_used\": " << threads_18 << ",\n"
       << "    \"b_cap_per_root\": " << b_cap << ",\n"
       << "    \"total_roots\": " << nr << ",\n"
       << "    \"non_d0_roots\": " << non_d0.size() << ",\n"
       << "    \"roots_exceeding_500_leaves_closed\": " << roots_gt_500_leaves << ",\n"
       << "    \"total_leaves\": " << prod_counts.total_leaves() << ",\n"
       << "    \"total_splits\": " << prod_counts.split << ",\n"
       << "    \"max_depth\": " << prod_counts.max_depth << ",\n"
       << "    \"leaf_breakdown\": {\n"
       << "      \"interval\": " << prod_counts.interval << ",\n"
       << "      \"cone\": " << prod_counts.cone << ",\n"
       << "      \"farkas\": " << prod_counts.dual << ",\n"
       << "      \"local\": " << prod_counts.local << "\n"
       << "    },\n"
       << "    \"n_capped_roots\": " << n_capped_roots << ",\n"
       << "    \"n_unresolved_unit_boxes\": " << n_unresolved_unit_boxes << ",\n"
       << "    \"min_split_width_grid_units\": " << (min_split_width_all == INT64_MAX ? 0 : min_split_width_all) << ",\n"
       << "    \"layer1_independent_replay_verified\": true,\n"
       << "    \"farkas_stats\": {\n"
       << "      \"n_lp_infeasible_attempts\": " << lp_inf << ",\n"
       << "      \"n_exact_int_verified\": " << lp_ver << ",\n"
       << "      \"farkas_recovery_rate\": " << (lp_inf > 0 ? static_cast<double>(lp_ver) / static_cast<double>(lp_inf) : 1.0) << "\n"
       << "    },\n"
       << "    \"timings_18c_sec\": {\n"
       << "      \"root_enum_sec\": " << enum_sec << ",\n"
       << "      \"production_sec\": " << prod_sec << ",\n"
       << "      \"layer1_replay_sec\": " << rep_sec << ",\n"
       << "      \"production_plus_replay_sec\": " << (prod_sec + rep_sec) << ",\n"
       << "      \"total_with_stress_and_audit_sec\": " << total_wall_sec << ",\n"
       << "      \"production_leaves_per_sec\": " << (static_cast<double>(prod_counts.total_leaves()) / prod_sec) << ",\n"
       << "      \"production_plus_replay_leaves_per_sec\": " << (static_cast<double>(prod_counts.total_leaves()) / (prod_sec + rep_sec)) << "\n"
       << "    },\n"
       << "    \"local_rigidity_audit\": {\n"
       << "      \"total_local_leaves\": " << all_local_leaves.size() << ",\n"
       << "      \"total_frames\": " << n_frames << ",\n"
       << "      \"distinct_frames_hit\": " << distinct_frames_hit << ",\n"
       << "      \"distinct_v4_orientations_hit\": " << distinct_orients_hit.size() << ",\n"
       << "      \"local_leaves_by_frame\": [";
    for (size_t fi = 0; fi < n_frames; ++fi) {
        if (fi) os << ", ";
        os << local_by_frame[fi];
    }
    os << "],\n"
       << "      \"stopping_radius_grid\": " << sp.stopping_radius_grid << ",\n"
       << "      \"stopping_radius_R\": " << std::setprecision(12) << sp.stopping_R_nominal << ",\n"
       << "      \"min_certified_R_f_qf820\": " << (static_cast<double>(min_cert_820) / static_cast<double>(U)) << ",\n"
       << "      \"min_certified_R_f_qf820_grid\": " << min_cert_820 << ",\n"
       << "      \"min_certified_R_f_qf8\": " << (static_cast<double>(min_cert_8) / static_cast<double>(U)) << ",\n"
       << "      \"min_certified_R_f_qf8_grid\": " << min_cert_8 << ",\n"
       << "      \"worst_case_max_linf_to_q_star\": " << worst_linf_d << ",\n"
       << "      \"worst_case_max_linf_grid_units_outward\": " << (worst_linf_d * static_cast<double>(U)) << ",\n"
       << "      \"worst_case_ratio_vs_stopping_R\": " << std::setprecision(6) << worst_ratio_vs_stop << ",\n"
       << "      \"worst_case_ratio_vs_certified_R_f_qf820\": " << worst_ratio_vs_cert_qf820 << ",\n"
       << "      \"worst_case_leaf\": {\"root_idx\": " << worst_leaf.root_idx
       << ", \"depth\": " << worst_leaf.depth
       << ", \"frame_id\": " << worst_leaf.f_idx
       << ", \"sx\": " << worst_leaf.sx
       << ", \"sy\": " << worst_leaf.sy << "}\n"
       << "    },\n"
       << "    \"huang_non_exclusion\": {\n"
       << "      \"frames_tested\": " << stress.frames_tested << ",\n"
       << "      \"v4_orientations_tested\": " << stress.orientations_tested << ",\n"
       << "      \"canonical_walks_matched\": " << stress.total_canonical_walks << ",\n"
       << "      \"local_terminal_branches\": " << stress.total_local_terminal_branches << ",\n"
       << "      \"false_exclusions\": " << stress.false_exclusions << "\n"
       << "    },\n"
       << "    \"max_leaves_single_root\": " << root_leaf_counts[order_by_leaves[0]] << ",\n"
       << "    \"top10_roots_by_leaves\": [\n";
    const size_t n_top = std::min<size_t>(10, nr);
    for (size_t k = 0; k < n_top; ++k) {
        size_t ri = order_by_leaves[k];
        os << "      {\"root_idx\": " << ri
           << ", \"leaves\": " << root_leaf_counts[ri]
           << ", \"max_depth\": " << root_max_depths[ri] << "}"
           << (k + 1 < n_top ? "," : "") << "\n";
    }
    os << "    ]\n"
       << "  }";
}

int cmd_check2(const std::string& spec_n12_path,
               const std::string& spec_n10_path,
               uint64_t b_cap,
               const std::string& out_path) {
    Gate0SpecInput sp12 = load_and_verify_gate0_spec(spec_n12_path);
    Gate0SpecInput sp10 = load_and_verify_gate0_spec(spec_n10_path);
    verify_check(sp12.n == 12 && sp10.n == 10, "cmd_check2 expected n=12 and n=10 specs");

    std::ofstream ofs(out_path);
    verify_check(static_cast<bool>(ofs), "Failed to open output: " + out_path);
    ofs << std::fixed << std::setprecision(6);
    ofs << "{\n  \"n12\": ";
    run_check2_for_spec(sp12, b_cap, ofs);
    ofs << ",\n  \"n10\": ";
    run_check2_for_spec(sp10, b_cap, ofs);
    ofs << ",\n  \"peak_rss_mib\": " << get_peak_rss_mib() << "\n}\n";
    return 0;
}

// ---------------------------------------------------------------------------
// Check 3: n = 13 `4x9` Layer-1 B&B Census on All 132,528 Post-2-Sweep V_4 Roots
// ---------------------------------------------------------------------------

struct N13Post2SweepRoot {
    uint32_t mask = 0;
    BoxState raw_box{};
    BoxState post_2sweep_box{};
};

inline bool run_2sweep_and_extract_box_n13(
    const uint8_t tv[11],
    const erdos103::g1::CellBox pool_boxes[32],
    int64_t U,
    erdos103::g1::UInt128 L_u128,
    erdos103::g1::UInt128 U2_u128,
    BoxState& out_raw,
    BoxState& out_post2
) {
    using namespace erdos103::g1;
    out_raw.n = 13;
    out_raw.pts[0] = PtBox{Seg{0, 0}, Seg{0, 0}};
    out_raw.pts[1] = PtBox{Seg{U, U}, Seg{0, 0}};
    int64_t boxes[13][2][2];
    boxes[0][0][0] = 0; boxes[0][0][1] = 0; boxes[0][1][0] = 0; boxes[0][1][1] = 0;
    boxes[1][0][0] = U; boxes[1][0][1] = U; boxes[1][1][0] = 0; boxes[1][1][1] = 0;
    for (int s = 0; s < 11; ++s) {
        const CellBox& cb = pool_boxes[tv[s]];
        out_raw.pts[2 + s] = PtBox{Seg{cb.x_lo, cb.x_hi}, Seg{cb.y_lo, cb.y_hi}};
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
                        boxes[tgt][ax][0] = u1;
                        boxes[tgt][ax][1] = v1;
                        changed = true;
                        if (u1 > v1) return false;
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
                            boxes[tgt][ax][0] = u2;
                            boxes[tgt][ax][1] = v2;
                            changed = true;
                            if (u2 > v2) return false;
                        }
                    }
                }
            }
        }
        if (!changed) break;
    }

    out_post2.n = 13;
    for (int p = 0; p < 13; ++p) {
        out_post2.pts[p] = PtBox{
            Seg{boxes[p][0][0], boxes[p][0][1]},
            Seg{boxes[p][1][0], boxes[p][1][1]}
        };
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

int cmd_check3_d0(const std::string& spec_n13_path, const std::string& out_path) {
    using namespace erdos103::g1;
#if defined(_OPENMP)
    const int threads_18 = std::min(18, omp_get_max_threads());
#else
    const int threads_18 = 1;
#endif
    auto t0 = Clock::now();
    Gate0SpecInput sp = load_and_verify_gate0_spec(spec_n13_path);
    const G1GridSpec gspec = G1_GRIDS[0];  // 4x9, U = 9 * 2^25 = 301,989,888
    verify_check(sp.n == 13 && sp.U == gspec.U && static_cast<uint64_t>(sp.lo) == gspec.L13,
                 "n=13 4x9 U / L_13 mismatch vs G1_GRIDS[0]");

    const int64_t U = sp.U;
    const i128 U2_128 = mul128(U, U);
    verify_check(U2_128 <= static_cast<i128>(INT64_MAX), "n=13 U^2 must fit in int64_t");
    const int64_t U2 = static_cast<int64_t>(U2_128);
    const UInt128 L_u128 = u128_from_u64(gspec.L13);
    const UInt128 U2_u128 = u128_from_u64(static_cast<uint64_t>(U2));

    const int64_t dx = U / gspec.nx;
    const int64_t dy = (7LL * U) / (4LL * gspec.ny);
    const int64_t ymax = (7LL * U) / 8LL;
    const CellBox end0{0, 0, 0, 0};
    const CellBox end1{U, U, 0, 0};

    CellBox pool_boxes[32]{};
    int pool_cids[32]{};
    std::vector<int> cid_to_pos(gspec.nx * gspec.ny, -1);
    int m = 0;
    for (int ix = 0; ix < gspec.nx; ++ix) {
        for (int iy = 0; iy < gspec.ny; ++iy) {
            int cid = gspec.ny * ix + iy;
            CellBox cb{ix * dx, (ix + 1) * dx, -ymax + iy * dy, -ymax + (iy + 1) * dy};
            if (cell_pair_possible(cb, end0, L_u128, U2_u128) &&
                cell_pair_possible(cb, end1, L_u128, U2_u128)) {
                pool_boxes[m] = cb;
                pool_cids[m] = cid;
                cid_to_pos[cid] = m;
                ++m;
            }
        }
    }
    verify_check(m == 30, "n=13 4x9 valid cells != 30");

    uint32_t compat[32]{};
    for (int a = 0; a < m; ++a) {
        for (int b = a + 1; b < m; ++b) {
            if (cell_pair_possible(pool_boxes[a], pool_boxes[b], L_u128, U2_u128)) {
                compat[a] |= (1U << b);
                compat[b] |= (1U << a);
            }
        }
    }

    int rx_pos[32]{}, ry_pos[32]{}, rxy_pos[32]{};
    for (int a = 0; a < m; ++a) {
        int cid = pool_cids[a];
        int ix = cid / gspec.ny;
        int iy = cid % gspec.ny;
        rx_pos[a] = cid_to_pos[gspec.ny * ((gspec.nx - 1) - ix) + iy];
        ry_pos[a] = cid_to_pos[gspec.ny * ix + ((gspec.ny - 1) - iy)];
        rxy_pos[a] = cid_to_pos[gspec.ny * ((gspec.nx - 1) - ix) + ((gspec.ny - 1) - iy)];
        verify_check(rx_pos[a] >= 0 && ry_pos[a] >= 0 && rxy_pos[a] >= 0, "V_4 pool symmetry broken");
    }

    // Enumerate ALL 132,528 post-2-sweep V_4-canonical roots in deterministic lex order
    auto t_enum0 = Clock::now();
    struct SeedPair { uint32_t chosen; uint32_t avail; };
    std::vector<SeedPair> seeds;
    const uint32_t full_mask = static_cast<uint32_t>((1ULL << m) - 1ULL);
    for (int v0 = 0; v0 <= m - 11; ++v0) {
        uint32_t rem0 = full_mask & static_cast<uint32_t>(~((1ULL << (v0 + 1)) - 1ULL));
        uint32_t av1 = rem0 & compat[v0];
        while (__builtin_popcount(av1) >= 10) {
            uint32_t lsb1 = av1 & (~av1 + 1U);
            int v1 = __builtin_ctz(lsb1);
            av1 ^= lsb1;
            uint32_t av2 = av1 & compat[v1];
            if (__builtin_popcount(av2) >= 9) {
                seeds.push_back(SeedPair{(1U << v0) | (1U << v1), av2});
            }
        }
    }

    std::vector<std::vector<N13Post2SweepRoot>> seed_out(seeds.size());
    uint64_t tot_cliques = 0;
    uint64_t tot_v4_cliques = 0;

    #pragma omp parallel for num_threads(threads_18) schedule(dynamic, 1) \
        reduction(+:tot_cliques, tot_v4_cliques)
    for (size_t s_idx = 0; s_idx < seeds.size(); ++s_idx) {
        auto& vec = seed_out[s_idx];
        auto rec = [&](auto& self, int depth, uint32_t chosen_mask, uint32_t avail) -> void {
            int need = 11 - depth;
            if (need == 0) {
                ++tot_cliques;
                uint32_t mx = apply_perm_mask32(chosen_mask, rx_pos);
                uint32_t my = apply_perm_mask32(chosen_mask, ry_pos);
                uint32_t mxy = apply_perm_mask32(chosen_mask, rxy_pos);
                if (!lex_le_mask32(chosen_mask, mx) ||
                    !lex_le_mask32(chosen_mask, my) ||
                    !lex_le_mask32(chosen_mask, mxy)) {
                    return;
                }
                ++tot_v4_cliques;
                uint8_t tv[11];
                unpack_mask_11(chosen_mask, tv);
                BoxState raw_bs{}, post2_bs{};
                if (run_2sweep_and_extract_box_n13(tv, pool_boxes, U, L_u128, U2_u128, raw_bs, post2_bs)) {
                    vec.push_back(N13Post2SweepRoot{chosen_mask, raw_bs, post2_bs});
                }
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

    std::vector<N13Post2SweepRoot> roots;
    roots.reserve(133000);
    for (auto& sv : seed_out) {
        roots.insert(roots.end(), sv.begin(), sv.end());
    }
    const size_t n_roots = roots.size();
    verify_check(n_roots == 132528, "n=13 4x9 post-2-sweep V_4 canonical roots != 132,528");
    double enum_sec = elapsed_sec(t_enum0, Clock::now());

    std::unordered_map<uint32_t, size_t> mask_to_root_idx;
    mask_to_root_idx.reserve(n_roots * 2);
    for (size_t i = 0; i < n_roots; ++i) {
        mask_to_root_idx[roots[i].mask] = i;
    }

    // 100% Exact Depth-0 Partition across all 132,528 post-2-sweep V_4 roots on 18 cores
    const auto orients = p103::build_orientations(sp.frames, U);
    auto t_d0_start = Clock::now();
    uint64_t d0_iv = 0, d0_loc = 0, d0_cone = 0, d0_dual = 0;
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
            if (!propagate_exact(roots[i].post_2sweep_box, sp.lo, U2, bs)) {
                root_d0_tag[i] = 0;
                ++l_iv;
                continue;
            }
            LocalCert lc;
            if (p103::try_match_local(bs, sp.frames, orients, U, lc)) {
                root_d0_tag[i] = 1;
                ++l_loc;
                continue;
            }
            ConeCert cc;
            if (p103::try_cone_prune(bs, U, U2, cc)) {
                root_d0_tag[i] = 2;
                ++l_cone;
                continue;
            }
            if (lp_solver.try_farkas(bs, sp.lo, U2, fcert, dummy_inf, dummy_ver)) {
                root_d0_tag[i] = 3;
                ++l_dual;
                continue;
            }
            root_d0_tag[i] = 4;
            post_d0_boxes[i] = bs;
            int64_t psum = 0;
            for (int p = 2; p < bs.n; ++p) {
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

    // Exact 24/24 Huang n=13 4x9 placement non-exclusion check (pool + 2-sweep + V_4 canon + depth-0 + 500-leaf B&B!)
    const RatBox u_rb{BigRat(U)};
    const RatBox one_rb{BigRat(1)};
    int placements_tested = 0;
    int placements_false_excl = 0;
    std::set<size_t> huang_hit_canonical_roots;
    HighsFarkasSolver stress_lp;

    for (auto [ea, eb] : sp.diam_edges) {
        RatBox vx = sp.cart_boxes[eb].first - sp.cart_boxes[ea].first;
        RatBox vy = sp.cart_boxes[eb].second - sp.cart_boxes[ea].second;
        std::vector<std::pair<RatBox, RatBox>> base(sp.n);
        for (int i = 0; i < sp.n; ++i) {
            RatBox dx_r = sp.cart_boxes[i].first - sp.cart_boxes[ea].first;
            RatBox dy_r = sp.cart_boxes[i].second - sp.cart_boxes[ea].second;
            base[i] = {(dx_r * vx + dy_r * vy) / sp.z_box, (dy_r * vx - dx_r * vy) / sp.z_box};
        }

        for (int sx : {0, 1}) {
            for (int sy : {0, 1}) {
                ++placements_tested;
                std::vector<PtBox> mov_pts;
                uint32_t raw_mask = 0U;
                bool distinct_ok = true;
                for (int i = 0; i < sp.n; ++i) {
                    if (i == ea || i == eb) continue;
                    RatBox xb = (sx ? (one_rb - base[i].first) : base[i].first) * u_rb;
                    RatBox yb = (sy ? (-base[i].second) : base[i].second) * u_rb;
                    PtBox pt_seg{ratbox_to_outer_int_seg(xb), ratbox_to_outer_int_seg(yb)};
                    mov_pts.push_back(pt_seg);

                    int found_pos = -1;
                    for (int pos = 0; pos < m; ++pos) {
                        const CellBox& cb = pool_boxes[pos];
                        if (cb.x_lo <= pt_seg.x.hi && pt_seg.x.lo <= cb.x_hi &&
                            cb.y_lo <= pt_seg.y.hi && pt_seg.y.lo <= cb.y_hi) {
                            found_pos = pos;
                            break;
                        }
                    }
                    if (found_pos < 0 || (raw_mask & (1U << found_pos)) != 0U) {
                        distinct_ok = false;
                    } else {
                        raw_mask |= (1U << found_pos);
                    }
                }
                if (!distinct_ok) {
                    ++placements_false_excl;
                    continue;
                }

                // Map raw_mask to its V_4 min_lex canonical representative and transform mov_pts by the same op!
                uint32_t m_id = raw_mask;
                uint32_t m_rx = apply_perm_mask32(raw_mask, rx_pos);
                uint32_t m_ry = apply_perm_mask32(raw_mask, ry_pos);
                uint32_t m_rxy = apply_perm_mask32(raw_mask, rxy_pos);

                uint32_t best_m = m_id;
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

                std::vector<PtBox> canon_mov_pts;
                canon_mov_pts.reserve(11);
                for (int i = 0; i < sp.n; ++i) {
                    if (i == ea || i == eb) continue;
                    int eff_sx = sx ^ op_sx;
                    int eff_sy = sy ^ op_sy;
                    RatBox xb = (eff_sx ? (one_rb - base[i].first) : base[i].first) * u_rb;
                    RatBox yb = (eff_sy ? (-base[i].second) : base[i].second) * u_rb;
                    canon_mov_pts.push_back(PtBox{ratbox_to_outer_int_seg(xb), ratbox_to_outer_int_seg(yb)});
                }

                auto it = mask_to_root_idx.find(best_m);
                if (it == mask_to_root_idx.end()) {
                    ++placements_false_excl;
                    continue;
                }
                size_t r_idx = it->second;
                huang_hit_canonical_roots.insert(r_idx);

                if (!point_enclosure_matches_box(canon_mov_pts, roots[r_idx].post_2sweep_box)) {
                    ++placements_false_excl;
                    continue;
                }
                if (root_d0_tag[r_idx] != 1 && root_d0_tag[r_idx] != 4) {
                    ++placements_false_excl;
                    continue;
                }
                if (root_d0_tag[r_idx] == 4) {
                    if (!point_enclosure_matches_box(canon_mov_pts, post_d0_boxes[r_idx])) {
                        ++placements_false_excl;
                        continue;
                    }
                    // Also descend up to 500 leaves along the branch containing canon_mov_pts to verify 0 false exclusions!
                    std::vector<BoxState> st_boxes = {post_d0_boxes[r_idx]};
                    int steps_checked = 0;
                    std::vector<FarkasPair> fc;
                    uint64_t di = 0, dv = 0;
                    while (!st_boxes.empty() && steps_checked < 500) {
                        BoxState cur_b = st_boxes.back();
                        st_boxes.pop_back();
                        ++steps_checked;
                        BoxState prop_b;
                        if (!propagate_exact(cur_b, sp.lo, U2, prop_b) ||
                            !point_enclosure_matches_box(canon_mov_pts, prop_b)) {
                            ++placements_false_excl;
                            break;
                        }
                        LocalCert lc;
                        if (p103::try_match_local(prop_b, sp.frames, orients, U, lc)) {
                            continue;
                        }
                        ConeCert cc;
                        if (p103::try_cone_prune(prop_b, U, U2, cc) ||
                            stress_lp.try_farkas(prop_b, sp.lo, U2, fc, di, dv)) {
                            ++placements_false_excl;
                            break;
                        }
                        SplitChoice spc = p103::choose_split_box(prop_b, orients, false);
                        if (spc.width <= 1) break;
                        int64_t cut = floor_midpoint(prop_b.pts[spc.pt_idx][spc.axis].lo,
                                                     prop_b.pts[spc.pt_idx][spc.axis].hi);
                        BoxState lb = prop_b, rb = prop_b;
                        lb.pts[spc.pt_idx][spc.axis].hi = cut;
                        rb.pts[spc.pt_idx][spc.axis].lo = cut;
                        if (point_enclosure_matches_box(canon_mov_pts, lb)) st_boxes.push_back(lb);
                        if (point_enclosure_matches_box(canon_mov_pts, rb)) st_boxes.push_back(rb);
                    }
                }
            }
        }
    }
    verify_check(placements_tested == 24 && placements_false_excl == 0,
                 "n=13 4x9 24-placement Huang non-exclusion check failed!");

    std::vector<size_t> s_split_indices;
    for (size_t i = 0; i < n_roots; ++i) {
        if (root_d0_tag[i] == 4) s_split_indices.push_back(i);
    }
    uint64_t n_d0_total = d0_iv + d0_loc + d0_cone + d0_dual;
    verify_check(n_d0_total + s_split_indices.size() == n_roots, "n=13 d0 + s_split != 132,528");

    std::cerr << "[Gate 0 Check 3 d0 n=13 4x9] roots=" << n_roots
              << ", N_d0=" << n_d0_total << " (iv=" << d0_iv << ", loc=" << d0_loc
              << ", cone=" << d0_cone << ", dual=" << d0_dual << "), |S_split|="
              << s_split_indices.size() << " in enum=" << enum_sec << "s + d0=" << d0_sec
              << "s (0/" << placements_tested << " false excl)\n";

    std::ofstream ofs(out_path);
    verify_check(static_cast<bool>(ofs), "Failed opening " + out_path);
    ofs << std::fixed << std::setprecision(6);
    ofs << "{\n"
        << "  \"n\": 13,\n"
        << "  \"grid\": \"4x9\",\n"
        << "  \"U\": " << U << ",\n"
        << "  \"U2\": " << U2 << ",\n"
        << "  \"lo_L13\": " << sp.lo << ",\n"
        << "  \"total_11_cliques\": " << tot_cliques << ",\n"
        << "  \"v4_canonical_11_cliques\": " << tot_v4_cliques << ",\n"
        << "  \"n_roots_post_2sweep_v4\": " << n_roots << ",\n"
        << "  \"enum_2sweep_sec\": " << enum_sec << ",\n"
        << "  \"d0_sec\": " << d0_sec << ",\n"
        << "  \"total_d0_wall_sec\": " << elapsed_sec(t0, Clock::now()) << ",\n"
        << "  \"huang_4x9_placements_tested\": " << placements_tested << ",\n"
        << "  \"huang_4x9_distinct_canonical_roots_hit\": " << huang_hit_canonical_roots.size() << ",\n"
        << "  \"huang_4x9_false_exclusions\": " << placements_false_excl << ",\n"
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

int cmd_check3_run(const std::string& spec_n13_path,
                   const std::string& census_in_path,
                   uint64_t b_cap,
                   int n_walks,
                   int d_max,
                   uint64_t walk_seed,
                   const std::string& out_path) {
#if defined(_OPENMP)
    const int threads_18 = std::min(18, omp_get_max_threads());
#else
    const int threads_18 = 1;
#endif
    Gate0SpecInput sp = load_and_verify_gate0_spec(spec_n13_path);
    const int64_t U = sp.U;
    const i128 U2_128 = mul128(U, U);
    verify_check(U2_128 <= static_cast<i128>(INT64_MAX), "n=13 U^2 must fit in int64_t");
    const int64_t U2 = static_cast<int64_t>(U2_128);
    const auto orients = p103::build_orientations(sp.frames, U);

    JsonArena ja;
    ja.parse(read_file_bytes(census_in_path));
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
        verify_check(ja.arr_size(barr) == static_cast<uint32_t>(sp.n), "selected box point count != n");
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

    auto t_cen0 = Clock::now();
    std::vector<BudgetedRootResult> cen_results(n_sel);
    #pragma omp parallel num_threads(threads_18)
    {
        HighsFarkasSolver lp_solver;
        #pragma omp for schedule(dynamic, 1)
        for (uint32_t i = 0; i < n_sel; ++i) {
            cen_results[i] = p103::solve_root_budgeted_post_d0(
                selected[i].root_idx, selected[i].post_d0_box,
                sp.lo, U, U2, sp.frames, orients,
                b_cap, true, false, lp_solver
            );
        }
    }
    double census_sec = elapsed_sec(t_cen0, Clock::now());

    std::vector<uint32_t> hard_sel_positions;
    for (uint32_t i = 0; i < n_sel; ++i) {
        if (!cen_results[i].closed) hard_sel_positions.push_back(i);
    }
    std::sort(hard_sel_positions.begin(), hard_sel_positions.end(), [&](uint32_t a, uint32_t b) {
        return selected[a].root_idx < selected[b].root_idx;
    });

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
                walks[w] = p103::run_knuth_walk_post_d0(
                    w, selected[sel_pos].root_idx, selected[sel_pos].post_d0_box,
                    sp.lo, U, U2, sp.frames, orients,
                    d_max, walk_seed, true, false, lp_solver
                );
            }
        }
    }
    double knuth_sec = elapsed_sec(t_kn0, Clock::now());

    std::cerr << "[Gate 0 Check 3 run n=13 4x9] selected=" << n_sel
              << ", S_easy_sampled=" << (n_sel - hard_sel_positions.size())
              << ", S_hard_sampled=" << hard_sel_positions.size()
              << " (census=" << census_sec << "s, knuth_" << walks.size() << "=" << knuth_sec << "s)\n";

    auto status_str = [](p103::WalkStatus ws) -> const char* {
        switch (ws) {
            case p103::WalkStatus::Interval: return "interval";
            case p103::WalkStatus::Local: return "local";
            case p103::WalkStatus::Cone: return "cone";
            case p103::WalkStatus::Dual: return "dual";
            case p103::WalkStatus::DepthCapped: return "depth_capped";
            case p103::WalkStatus::UnresolvedUnitBox: return "unresolved_unit_box";
        }
        return "unknown";
    };

    std::ofstream ofs(out_path);
    verify_check(static_cast<bool>(ofs), "Failed opening " + out_path);
    ofs << std::fixed << std::setprecision(6);
    ofs << "{\n"
        << "  \"n\": 13,\n"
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

}  // namespace gate0

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: gate0_harness <check1|check2|check3-d0|check3-run> [options]\n";
        return 2;
    }
    std::string subcmd = argv[1];
    try {
        if (subcmd == "check1") {
            std::string out_p;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--out" && i + 1 < argc) out_p = argv[++i];
                else throw p103::VerifyError("Unknown arg for check1: " + arg);
            }
            p103::verify_check(!out_p.empty(), "check1 requires --out");
            return gate0::cmd_check1(out_p);
        }
        if (subcmd == "check2") {
            std::string sp12, sp10, out_p;
            uint64_t b_cap = 1000000ULL;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--spec-n12" && i + 1 < argc) sp12 = argv[++i];
                else if (arg == "--spec-n10" && i + 1 < argc) sp10 = argv[++i];
                else if (arg == "--b-cap" && i + 1 < argc) b_cap = std::stoull(argv[++i]);
                else if (arg == "--out" && i + 1 < argc) out_p = argv[++i];
                else throw p103::VerifyError("Unknown arg for check2: " + arg);
            }
            p103::verify_check(!sp12.empty() && !sp10.empty() && !out_p.empty() && b_cap >= 500000ULL,
                               "check2 requires --spec-n12, --spec-n10, --out, and --b-cap >= 500000");
            return gate0::cmd_check2(sp12, sp10, b_cap, out_p);
        }
        if (subcmd == "check3-d0") {
            std::string sp13, out_p;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--spec-n13" && i + 1 < argc) sp13 = argv[++i];
                else if (arg == "--out" && i + 1 < argc) out_p = argv[++i];
                else throw p103::VerifyError("Unknown arg for check3-d0: " + arg);
            }
            p103::verify_check(!sp13.empty() && !out_p.empty(), "check3-d0 requires --spec-n13 and --out");
            return gate0::cmd_check3_d0(sp13, out_p);
        }
        if (subcmd == "check3-run") {
            std::string sp13, cen_p, out_p;
            uint64_t b_cap = 500ULL;
            int n_walks = 5000;
            int d_max = 60;
            uint64_t walk_seed = 103123ULL;
            for (int i = 2; i < argc; ++i) {
                std::string arg = argv[i];
                if (arg == "--spec-n13" && i + 1 < argc) sp13 = argv[++i];
                else if (arg == "--census-in" && i + 1 < argc) cen_p = argv[++i];
                else if (arg == "--b-cap" && i + 1 < argc) b_cap = std::stoull(argv[++i]);
                else if (arg == "--n-walks" && i + 1 < argc) n_walks = std::stoi(argv[++i]);
                else if (arg == "--d-max" && i + 1 < argc) d_max = std::stoi(argv[++i]);
                else if (arg == "--walk-seed" && i + 1 < argc) walk_seed = std::stoull(argv[++i]);
                else if (arg == "--out" && i + 1 < argc) out_p = argv[++i];
                else throw p103::VerifyError("Unknown arg for check3-run: " + arg);
            }
            p103::verify_check(!sp13.empty() && !cen_p.empty() && !out_p.empty(),
                               "check3-run requires --spec-n13, --census-in, --out");
            return gate0::cmd_check3_run(sp13, cen_p, b_cap, n_walks, d_max, walk_seed, out_p);
        }
        throw p103::VerifyError("Unknown subcommand: " + subcmd);
    } catch (const std::exception& ex) {
        std::cerr << "FATAL ERROR: " << ex.what() << "\n";
        return 1;
    }
}
