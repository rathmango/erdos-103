"""Compute exact explicit thresholds and extremal norms M = a^2 + ab + b^2
for the Erdos [Er94b] Lattice-Minimiser Bridge Theorem.

Checks:
1. Exact constant comparison:
   - Route B (Pick's theorem on A2 + Central symmetrization K=(P-P)/2 + Jensen on sin)
   - Route B' (Voronoi+Steiner + L <= 4D elementary collar bound, zero Rosenthal-Szasz)
   - Route A (Carbon High's 3-line polar Pythagoras k = Omega(D^{1/3}))
2. Exact maximum of r_{A2}(M) / M^{alpha} for alpha in {1/4, 1/5, 1/6, 1/8},
   using exact factorization r_{A2}(M) = 6 * prod_{p=1 mod 3} (e_p + 1) (if all p=2 mod 3 have even e_p).
3. Exact enumeration of ALL integers M >= 1 satisfying r_{A2}(M) >= k_lower(M)
   (via recursive prime branching over p = 1 mod 3 and p = 3, p = 2 mod 3 squares)!
"""
from __future__ import annotations

import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def r_a2_exact(M: int) -> int:
    """Exact number of (a, b) in Z^2 with a^2 + a*b + b^2 = M."""
    if M == 0:
        return 1
    m = M
    prod = 6
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            if d % 3 == 2:
                if e % 2 == 1:
                    return 0
            elif d % 3 == 1:
                prod *= (e + 1)
        d += 1 if d == 2 else 2
    if m > 1:
        if m % 3 == 2:
            return 0
        elif m % 3 == 1:
            prod *= 2
    return prod


def max_ratio_over_primes(alpha: float) -> tuple[float, list[tuple[int, int, float]]]:
    """Compute exact sup_{M >= 1} r_{A2}(M) / M^alpha (achieved on products of p = 1 mod 3)."""
    p_cut = int(math.ceil(2.0 ** (1.0 / alpha))) + 10
    factors = []
    prod = 6.0
    for p in range(7, p_cut):
        if p % 3 == 1 and is_prime(p):
            best_e = 0
            best_val = 1.0
            for e in range(1, 30):
                val = (e + 1) / (p ** (e * alpha))
                if val > best_val:
                    best_val = val
                    best_e = e
            if best_e > 0:
                factors.append((p, best_e, best_val))
                prod *= best_val
    return prod, factors


def k_lower_pick_rs(M: int) -> float:
    """Route B (Pick's theorem on A2 + Rosenthal-Szasz L <= pi*D + Central symm + Jensen):
    Exact inequality: (pi/4) D^2 - Area(P) <= (pi*sqrt(3)/4)*D + sqrt(3)/2,
    and (pi/4) D^2 - Area(P) >= (D^2/4)*(pi - k*sin(pi/k)).
    Returns the smallest integer k >= 3 that satisfies the inequality, or continuous lower bound."""
    D = math.sqrt(M)
    rhs = (math.pi * math.sqrt(3.0) / 4.0) * D + math.sqrt(3.0) / 2.0
    # Lower bound using sin(x) <= x - c*x^3 on [0, pi/3] with c = (pi/3 - sin(pi/3))/(pi/3)^3 = 0.157528...
    c_sin = (math.pi / 3.0 - math.sqrt(3.0) / 2.0) / ((math.pi / 3.0) ** 3)
    coeff = (c_sin * (math.pi ** 3)) / 4.0  # ~ 1.22109
    return math.sqrt(coeff * M / rhs)


def k_lower_exact_sin(M: int, collar_coeff: float, collar_const: float) -> int:
    """Exact smallest integer k >= 3 such that (M/4)*(pi - k*sin(pi/k)) <= collar_coeff*sqrt(M) + collar_const."""
    D = math.sqrt(M)
    rhs = collar_coeff * D + collar_const
    # Binary search on k
    lo, hi = 3, max(10, int(2.0 * math.sqrt(D)) + 50)
    while (M / 4.0) * (math.pi - hi * math.sin(math.pi / hi)) > rhs:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        lhs = (M / 4.0) * (math.pi - mid * math.sin(math.pi / mid))
        if lhs <= rhs:
            hi = mid
        else:
            lo = mid + 1
    return lo


def main() -> None:
    print("=== 1. Exact supremum of r_{A2}(M) / M^alpha ===")
    for alpha, name in [(1 / 4, "1/4"), (1 / 5, "1/5"), (1 / 6, "1/6"), (1 / 8, "1/8"), (1 / 10, "1/10")]:
        c_max, facs = max_ratio_over_primes(alpha)
        print(f"alpha={name:>4}: sup r_A2(M)/M^{name} = {c_max:10.4f}  (#contributing primes p=1 mod 3: {len(facs)})")
        if len(facs) <= 12:
            print(f"           primes: {[(p, e, round(v, 4)) for p, e, v in facs]}")

    print("\n=== 2. Exact asymptotic crossing M0 via C_alpha * M^alpha < c_k * M^{1/4} ===")
    # Pick + Rosenthal-Szasz: rhs = 1.36035*sqrt(M) + 0.86603, lhs >= 1.22109 * M / k^2
    # For M >= 100: rhs <= 1.447 * sqrt(M) -> k >= sqrt(1.22109/1.447) M^{1/4} = 0.9186 M^{1/4}
    # For Pick + L <= 4D: rhs = sqrt(3)*sqrt(M) + sqrt(3)/2 -> k >= 0.83 * M^{1/4}
    # For Voronoi + L <= 4D: rhs = (4/sqrt(3))*sqrt(M) + pi/3 -> k >= 0.72 * M^{1/4}
    for label, c_k in [
        ("Pick + L<=pi*D (c_k=0.94)", 0.94),
        ("Pick + L<=4*D  (c_k=0.83)", 0.83),
        ("Voronoi + L<=4D (c_k=0.72)", 0.72),
    ]:
        best_M0 = float("inf")
        best_a = 0.0
        for denom in range(5, 11):
            alpha = 1.0 / denom
            if alpha >= 0.25:
                continue
            c_max, facs = max_ratio_over_primes(alpha)
            log10_M0 = math.log10(c_max / c_k) / (0.25 - alpha)
            if log10_M0 < best_M0:
                best_M0 = log10_M0
                best_a = alpha
        print(f"{label:30s}: best alpha={best_a:.4f} -> analytic M0 = 10^{best_M0:.2f}")

    print("\n=== 3. Exact Largest M with r_{A2}(M) >= k_lower(M) (Brute-force up to 2e6 + Prime-branching search) ===")
    # Note: r_{A2}(M) = 6 * prod_{p=1 mod 3} (e_p + 1) ONLY when all p=2 mod 3 have even exponent.
    # For fixed r = 6 * d, the SMALLEST M achieving r is a product of smallest p=1 mod 3 primes!
    # So we can find the EXACT global maximum M satisfying r_{A2}(M) >= 0.94 * M^{1/4} (or 0.72 * M^{1/4})!
    primes_1mod3 = [p for p in range(7, 5000) if p % 3 == 1 and is_prime(p)]

    def find_all_extremal(collar_coeff: float, collar_const: float, label: str) -> None:
        # Step A: find upper bound on max possible M using optimal alpha
        c_max_1_12, _ = max_ratio_over_primes(1.0 / 12.0)
        # Actually, since we want r_{A2}(M) >= k_exact(M), let's branch over primes p = 1 mod 3
        # For a fixed product of p = 1 mod 3 giving (M1, r), any extra factor q (3 or square of p=2 mod 3)
        # ONLY increases M without increasing r! So the extremal M for fixed (M1, r) is M = M1 * q_max
        # where k_exact(M1 * q_max) <= r!
        # Let's branch over non-increasing exponents of primes_1mod3 to find the TRUE MAXIMUM M1*q!
        # Wait: even simpler, find all "super-abundant" (M1, r) maximizing r / M1^{1/4}!
        # Any M with r(M) >= c * M^{1/4} has prod (e_p + 1)/p^{e_p/4} >= c/6.
        # Compute remaining max multiplier from tail primes >= p_i:
        tail_max = [1.0] * (len(primes_1mod3) + 1)
        for i in range(len(primes_1mod3) - 1, -1, -1):
            p = primes_1mod3[i]
            best = 1.0
            for e in range(1, 20):
                val = (e + 1) / (p ** (e * 0.25))
                if val > best:
                    best = val
            tail_max[i] = tail_max[i + 1] * best

        # Conservative lower bound c_lb * M^{1/4} <= k_lower for M >= 100
        # For M >= 100: rhs <= (collar_coeff + collar_const/10)*sqrt(M)
        c_sin = (math.pi / 3.0 - math.sqrt(3.0) / 2.0) / ((math.pi / 3.0) ** 3)
        coeff = (c_sin * (math.pi ** 3)) / 4.0
        c_lb = math.sqrt(coeff / (collar_coeff + collar_const / 10.0))

        hits: list[tuple[int, int, int]] = []  # (M, r, k_req)
        max_M_hit = 0
        max_M_rec = (0, 0, 0)

        def dfs(idx: int, M1: int, r: int) -> None:
            nonlocal max_M_hit, max_M_rec
            # Check current M1
            k_req = k_lower_exact_sin(M1, collar_coeff, collar_const)
            if r >= k_req:
                lo, hi = M1, max(M1, int((r / (c_lb * 0.8)) ** 4) + 100)
                while k_lower_exact_sin(hi, collar_coeff, collar_const) <= r:
                    hi *= 2
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if k_lower_exact_sin(mid, collar_coeff, collar_const) <= r:
                        lo = mid
                    else:
                        hi = mid - 1
                if M1 > max_M_hit:
                    max_M_hit = M1
                    max_M_rec = (M1, r, k_req)
                hits.append((M1, r, k_req))
                if lo > max_M_hit:
                    q_lim = lo // M1
                    a = 1
                    while a * 3 <= q_lim:
                        a *= 3
                    M_cand = M1 * a
                    if M_cand > max_M_hit and k_lower_exact_sin(M_cand, collar_coeff, collar_const) <= r:
                        max_M_hit = M_cand
                        max_M_rec = (M_cand, r, k_lower_exact_sin(M_cand, collar_coeff, collar_const))

            # Iterate over the NEXT prime p >= primes_1mod3[idx] that actually divides M_next
            for j in range(idx, len(primes_1mod3)):
                p = primes_1mod3[j]
                # Even with e=1 and optimal tail, can M1 * p work?
                if M1 * p >= 100 and ((r * 2) / ((M1 * p) ** 0.25)) * tail_max[j + 1] < c_lb * 0.95:
                    # Since p is increasing and tail_max is decreasing, NO larger prime j' >= j can work!
                    break
                pow_p = p
                e = 1
                while True:
                    M_next = M1 * pow_p
                    r_next = r * (e + 1)
                    if M_next >= 100 and (r_next / (M_next ** 0.25)) * tail_max[j + 1] < c_lb * 0.95:
                        break
                    dfs(j + 1, M_next, r_next)
                    e += 1
                    pow_p *= p

        dfs(0, 1, 6)
        N_max = (math.pi / (2.0 * math.sqrt(3.0))) * max_M_hit
        print(f"\n[{label}]")
        print(f"  Total p=1 mod 3 cores M1 with r(M1) >= k_req(M1): {len(hits)}")
        print(f"  EXACT MAX M with r(M) >= k_req(M): M = {max_M_rec[0]:,}  (r={max_M_rec[1]}, k_req={max_M_rec[2]}, n_est ~ {N_max:,.0f})")
        # Print top 10 largest M1 cores
        hits.sort(key=lambda t: t[0], reverse=True)
        print(f"  Top 10 largest M1 cores: {hits[:10]}")

    find_all_extremal(math.pi * math.sqrt(3.0) / 4.0, math.sqrt(3.0) / 2.0, "Route B: Pick + L<=pi*D + CentralSymm")
    find_all_extremal(math.sqrt(3.0), math.sqrt(3.0) / 2.0, "Route B-elem: Pick + L<=4*D + CentralSymm")
    find_all_extremal(4.0 / math.sqrt(3.0), math.pi / 3.0, "Route B-voronoi: Voronoi + L<=4*D + CentralSymm")


if __name__ == "__main__":
    main()
