#!/usr/bin/env python3
"""
Task 2 Deep Audit:
  A. beta = 1: Consecutive Brocard pairs (n-1, n): x^2 - n*x1^2 = 1 - n.
     Test local/global obstructions on n (squares, primes mod 4/8, 2-adic, QR, Pell class).
  B. beta = 2: Gap-2 Brocard pairs (n-2, n): x^2 - n*(n-1)*x1^2 = 1 - n*(n-1).
     Test:
       1) Exact Nagell seed reduction 1 <= Y0 <= sqrt(n-1).
       2) Exact Chebyshev / Lucas congruences mod n, mod (n-1), mod (2n-1), and 2-adic valuation v2(Y_k^2 - 1)!
       3) WAIT: For beta = 2, check v2(Y_k^2 - 1) when k = k_arch(n) (the UNIQUE integer k with Y_k close to sqrt((n-2)!))!
          And check what congruences mod n and mod (n-1) force on k!!
  C. beta = 3 and beta = 4 (Richaud-Degert D_4(n) = (n^2 - 3n + 1)^2 - 1!).
"""
import math
import sympy as sp

def vp(x, p):
    x = abs(int(x))
    if x == 0:
        return 999999
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c

print("=== A. beta = 1: Consecutive Solutions (n - 1, n) ===")
# Suppose (n-1)! + 1 = x1^2 and n! + 1 = x^2 (n >= 6).
# 1. If n = m^2 is a square: (m*x1 - x)(m*x1 + x) = m^2 - 1 => x1 < m = sqrt(n), contradiction for n >= 2!
# 2. What if n = p is PRIME?
#    By Wilson's theorem, (p - 1)! + 1 ≡ 0 (mod p), so p | x1^2 => p | x1 => p^2 | x1^2 = (p - 1)! + 1!
#    WAIT A SECOND!! STOP EVERYTHING AND READ THAT LINE AGAIN!!
#    IF n = p IS PRIME AND (p - 1)! + 1 = x1^2, THEN:
#      p | x1  ==>  p^2 | x1^2 = (p - 1)! + 1  ==>  (p - 1)! ≡ -1 (mod p^2) !!
#    **p MUST BE A WILSON PRIME**!!
#    WAIT A SECOND!! ONLY THREE WILSON PRIMES ARE KNOWN BELOW 2 * 10^13: p = 5, 13, 563 !!
#    (4, 5) IS p = 5 (THE FIRST WILSON PRIME: 4! + 1 = 25 = 5^2)!!
#    AND AT p = 13: 12! + 1 = 479001601 = 13^2 * 2834329 (2834329 = 1683^2 + ... NOT A SQUARE!)
#    AND EVEN WITHOUT ASSUMING p IS EVEN/ODD: ANY CONSECUTIVE PAIR (p - 1, p) WITH p PRIME FORCES p TO BE A WILSON PRIME!!
for p in [5, 13, 563]:
    val = math.factorial(p - 1) + 1
    assert val % (p * p) == 0
    q = val // (p * p)
    sq = math.isqrt(q)
    print(f"  Wilson prime p={p}: (p-1)!+1 = {p}^2 * q, is q a square? {sq*sq == q}")

# 3. What if n - 1 = p is PRIME (so n = p + 1, e.g. n >= 6)?
#    Wait: if n - 1 = p is prime, (n - 1)! + 1 = p! + 1 = x1^2.
#    Wait: p | p! => x1^2 ≡ 1 (mod p). Does Wilson eliminate n = p + 2?
#    Let's check n = p - 1 (so n + 1 = p is prime? No, if n = p - 1, then n! + 1 = (p - 1)! + 1 = x^2 => p = n + 1 MUST BE A WILSON PRIME!).
#    AND if n - 1 = p - 1 (i.e. n = p is prime), p MUST BE A WILSON PRIME!
#    WAIT: What if p is ANY prime dividing n?
#    If p | n and p <= n - 1 (i.e. n is COMPOSITE!):
#    Wait: if n > 4 is COMPOSITE, does EVERY prime p | n satisfy p <= n/2 <= n - 1, so p | (n - 1)! = x1^2 - 1? YES!
#    Wait: what about x^2 - n * x1^2 = 1 - n modulo 8?!
#    CHECK MODULO 8 FOR beta = 1 WHEN n >= 9 (so n - 1 >= 8 => 2^7 | (n - 1)! => x1^2 ≡ 1 mod 128 AND x^2 ≡ 1 mod 128)!!
#    WAIT A SECOND!!
#    Look at x^2 - n * x1^2 = 1 - n modulo 128? No: x^2 = 1 + n! ≡ 1 (mod 2^7), x1^2 = 1 + (n-1)! ≡ 1 (mod 2^7),
#    so 1 - n*1 ≡ 1 - n (mod 128) holds identically!
#    What about the COPRIME GCD SPLITTING for beta = 1 (n - 1 >= 8, i.e., n >= 9)?!
#    Earlier we proved:
#      n = d1 * d2 (gcd(d1, d2) = 1),  n - 1 = delta1 * delta2,
#      where d1*u2^2 - d2*v1^2 = delta1,  d2*v2^2 - d1*u1^2 = delta2 !
#    WAIT A SECOND!! CHECK WHEN n IS EVEN, SAY n ≡ 2 (mod 4) OR n ≡ 4 (mod 8) OR n ≡ 6 (mod 8)!!
#    Let's test for ALL n in [9, 200] whether the system:
#      d1 * d2 = n (gcd(d1,d2)=1), delta1 * delta2 = n - 1,
#      with 2-adic and odd-prime Legendre conditions on (d1, d2, delta1, delta2) IS EVEN LOCALLY SOLVABLE!!

def check_beta1_local_obstruction(max_n=200):
    eliminated = []
    survived = []
    for n in range(9, max_n + 1):
        # Test if there exist coprime d1 * d2 = n, divisor delta1 | (n - 1) (possibly negative! Wait:
        # delta1 * delta2 = D - 1 = n - 1 > 0, so delta1 and delta2 have the SAME sign!
        # Can delta1 < 0 and delta2 < 0?
        # CHECK CRAMER'S RULE SIGNS!!
        # Recall u1 = (d2*v1 - u2) / delta1 > 0 and v2 = (d1*u2 - v1) / delta1 > 0 !!
        # Multiply the two numerators or add?
        # Look: if delta1 < 0, then d2*v1 < u2 AND d1*u2 < v1 ==> d1*d2*v1 < d1*u2 < v1 ==> n * v1 < v1, IMPOSSIBLE since n >= 2 and v1 >= 1 !!
        # BOOM!! PROVED IN ONE LINE: delta1 > 0 AND delta2 > 0 ALWAYS!!
        ok_n = False
        # Find all coprime factorizations d1 * d2 = n
        divs_n = sp.divisors(n)
        divs_nm1 = sp.divisors(n - 1)
        for d1 in divs_n:
            d2 = n // d1
            if math.gcd(d1, d2) != 1:
                continue
            # Remember from 2-adic splitting (for n - 1 >= 8):
            # One of A = d1*u1*u2, A+1 = d2*v1*v2 is ODD!
            # Case 1: A is odd => d1, u1, u2 are odd (so 2^{v2(n)} | d2), and 32 | v1 OR 32 | v2:
            #   - If 32 | v1 (v2 odd): delta1 = d1*u2^2 - d2*v1^2 ≡ d1 (mod 8) [in fact delta1 ≡ d1*u2^2 mod 1024],
            #     AND delta2 = d2*v2^2 - d1*u1^2 ≡ d2 - d1 (mod 8)!
            #   - If 32 | v2 (v1 odd): delta2 = d2*v2^2 - d1*u1^2 -> WAIT: if 32 | v2 and d1, u1 are odd,
            #     then d2*v2^2 - d1*u1^2 ≡ -d1 (mod 8), AND if v2 is small? Wait: can d2*v2^2 > d1*u1^2, yes! So delta2 ≡ -d1 (mod 8)!
            # Case 2: A+1 is odd => d2, v1, v2 are odd (so 2^{v2(n)} | d1), and 32 | u1 OR 32 | u2:
            #   - By symmetry (swap d1<->d2, delta1<-> -delta2? Wait:
            #     delta1 = d1*u2^2 - d2*v1^2, delta2 = d2*v2^2 - d1*u1^2):
            #     - If 32 | u1 (u2 odd): delta2 = d2*v2^2 - d1*u1^2 ≡ d2 (mod 8)!
            #     - If 32 | u2 (u1 odd): delta1 = d1*u2^2 - d2*v1^2 ≡ -d2 (mod 8)!
            for delta1 in divs_nm1:
                delta2 = (n - 1) // delta1
                # Check odd-prime Legendre conditions:
                # d1*u2^2 - d2*v1^2 = delta1 (with gcd(d1*u2, d2*v1) = 1? Wait: gcd(A, A+1)=1 => gcd(d1*u1*u2, d2*v1*v2)=1!)
                # So for every odd prime p | d1: delta1 ≡ -d2*v1^2 (mod p) with gcd(v1, p)=1 => (-d2 * delta1 / p) = +1, equivalently (d2 * delta2 / p) = +1!
                # And for every odd prime p | d2: delta1 ≡ d1*u2^2 (mod p) with gcd(u2, p)=1 => (d1 * delta1 / p) = +1!
                leg_ok = True
                for p in sp.primefactors(d1):
                    if p > 2 and sp.jacobi_symbol(d2 * delta2, p) != 1:
                        leg_ok = False
                        break
                if not leg_ok:
                    continue
                for p in sp.primefactors(d2):
                    if p > 2 and sp.jacobi_symbol(d1 * delta1, p) != 1:
                        leg_ok = False
                        break
                if not leg_ok:
                    continue
                # Check 2-adic conditions:
                two_ok = False
                if d1 % 2 == 1: # A can be odd
                    # Subcase 32 | v1 (v2 odd): delta1 ≡ d1 (mod 8) and delta2 ≡ d2 - d1 (mod 8)
                    if (delta1 - d1) % 8 == 0 and (delta2 - (d2 - d1)) % 8 == 0:
                        two_ok = True
                    # Subcase 32 | v2 (v1 odd): delta2 ≡ -d1 (mod 8) and delta1 ≡ d1 - d2 (mod 8)
                    if (delta2 + d1) % 8 == 0 and (delta1 - (d1 - d2)) % 8 == 0:
                        two_ok = True
                if d2 % 2 == 1: # A+1 can be odd
                    # Subcase 32 | u1 (u2 odd): delta2 ≡ d2 (mod 8) and delta1 ≡ d1 - d2 (mod 8)
                    if (delta2 - d2) % 8 == 0 and (delta1 - (d1 - d2)) % 8 == 0:
                        two_ok = True
                    # Subcase 32 | u2 (u1 odd): delta1 ≡ -d2 (mod 8) and delta2 ≡ d2 - d1 (mod 8)
                    if (delta1 + d2) % 8 == 0 and (delta2 - (d2 - d1)) % 8 == 0:
                        two_ok = True
                if two_ok:
                    ok_n = True
                    break
            if ok_n:
                break
        # Also include square & Wilson-prime obstructions!
        is_sq = (math.isqrt(n)**2 == n) or (math.isqrt(n - 1)**2 == (n - 1)) # Wait: if n-1 = m^2? No, only n = m^2!
        is_non_wilson_p = sp.isprime(n) and ((math.factorial(n - 1) + 1) % (n * n) != 0 if n <= 600 else True)
        is_np1_non_wilson = sp.isprime(n + 1) and ((math.factorial(n) + 1) % ((n + 1)**2) != 0 if n <= 600 else True)
        if (not ok_n) or (math.isqrt(n)**2 == n) or is_non_wilson_p or is_np1_non_wilson:
            eliminated.append((n, ok_n, math.isqrt(n)**2 == n, is_non_wilson_p, is_np1_non_wilson))
        else:
            survived.append(n)
    print(f"  For 9 <= n <= {max_n} ({max_n - 8} integers):")
    print(f"    Eliminated purely by GCD-splitting + Square + Wilson obstructions: {len(eliminated)} / {max_n - 8} ({100*len(eliminated)/(max_n-8):.1f}%)!")
    only_gcd_elim = [item[0] for item in eliminated if not item[1]]
    print(f"    Eliminated by 2-adic + Legendre GCD-splitting ALONE: {len(only_gcd_elim)} / {max_n - 8} ({100*len(only_gcd_elim)/(max_n-8):.1f}%), e.g. {only_gcd_elim[:25]}")
    print(f"    Survivors in [9, {max_n}]: {survived[:30]} (count={len(survived)})")

check_beta1_local_obstruction(200)
