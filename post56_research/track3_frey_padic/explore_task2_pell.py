#!/usr/bin/env python3
"""
Task 2 Exploration: Coupled Pell / Richaud-Degert equations and Coprime GCD Splitting
for close Brocard solution pairs (n - beta, n), beta = 1, 2, 3, 4.
"""
import math
import sympy as sp

# 1. Check all known Brocard pairs (4, 5), (5, 7), (4, 7) against the Pell equations!
print("=== 1. Known Brocard Pairs (4,5) [beta=1], (5,7) [beta=2], (4,7) [beta=3] ===")
sols = {4: 5, 5: 11, 7: 71}
for n1, x1 in sols.items():
    for n2, x2 in sols.items():
        if n2 > n1:
            beta = n2 - n1
            D = math.factorial(n2) // math.factorial(n1)
            lhs = x2**2 - D * (x1**2)
            rhs = 1 - D
            assert lhs == rhs
            print(f"  Pair ({n1}, {n2}) [beta={beta}]: D={D}, {x2}^2 - {D}*{x1}^2 = {lhs} == 1 - {D}")

# 2. For beta = 2: D_2(n) = n*(n-1).
# Verify our Fundamental Seed Reduction Theorem:
# Every solution (X >= 0, Y >= 1) to X^2 - n*(n-1)*Y^2 = 1 - n*(n-1)
# descends via (X', Y') = (|(2n-1)X - 2n(n-1)Y|, (2n-1)Y - 2X) to a seed (X0, Y0) with:
#   0 <= X0 <= (n-1)*Y0  AND  1 <= Y0 <= isqrt(n - 1) !!
print("\n=== 2. Auditing beta = 2 Fundamental Seed Theorem for 2 <= n <= 200 ===")
non_principal_ns = []
for n in range(2, 201):
    D = n * (n - 1)
    seeds = []
    for Y0 in range(1, math.isqrt(n - 1) + 1):
        val = D * (Y0**2) - (D - 1)
        X0 = math.isqrt(val)
        if X0 * X0 == val:
            assert X0 <= (n - 1) * Y0
            seeds.append((X0, Y0))
    assert (1, 1) in seeds
    if len(seeds) > 1:
        non_principal_ns.append((n, D - 1, sp.factorint(D - 1), seeds))

print(f"  Out of n = 2..200, non-principal seeds (Y0 > 1) exist for {len(non_principal_ns)} values of n:")
for item in non_principal_ns[:15]:
    print(f"    n={item[0]:3d}, n^2-n-1={item[1]:5d} = {item[2]}, seeds={item[3]}")

# WAIT A SECOND! Look at WHY non-principal seeds occur for n^2 - n - 1!
# X0^2 = n*(n-1)*Y0^2 - (n^2 - n - 1) = (n^2 - n)*(Y0^2 - 1) + 1 !
# Wait: X0^2 - 1 = n*(n-1)*(Y0^2 - 1) !!
# STOP AND READ THAT EQUATION FOR ANY FUNDAMENTAL SEED (X0, Y0) WITH 1 <= Y0 <= sqrt(n-1) !!
#   X0^2 - 1 = n * (n - 1) * (Y0^2 - 1) !!
# AND in an actual Brocard pair (n-2, n), ANY orbit starting from (±X0, Y0) has:
#   X_k ≡ (±1)^... * X0 (mod n) AND (mod n-1)!!
# WAIT A SECOND!! Look at X0^2 - 1 = n*(n-1)*(Y0^2 - 1):
# Since n*(n-1) divides X0^2 - 1, X0^2 ≡ 1 (mod n) AND X0^2 ≡ 1 (mod n-1)!!
# Even better: since gcd(n, n-1) = 1, X0^2 ≡ 1 (mod n*(n-1))!!
# If Y0 > 1, then X0 > 1 and X0 < n * Y0 <= n * sqrt(n-1) < n^(3/2)!
print("\n  Check X0 mod n and X0 mod (n-1) for non-principal seeds:")
for n, nm, fac, seeds in non_principal_ns[:10]:
    for X0, Y0 in seeds:
        if Y0 > 1:
            print(f"    n={n}: (X0, Y0)=({X0}, {Y0}), X0 mod n = {X0 % n}, X0 mod (n-1) = {X0 % (n-1)}, gcd(X0-1, n*(n-1))={math.gcd(X0-1, n*(n-1))}, gcd(X0+1, n*(n-1))={math.gcd(X0+1, n*(n-1))}")

# 3. NOW CHECK THE COPRIME GCD SPLITTING FOR GENERAL beta >= 1 (especially beta = 1 and beta = 2)!!
print("\n=== 3. Coprime GCD Splitting Analysis of (x - 1)(x + 1) = D_beta(n) * (x1 - 1)(x1 + 1) ===")
# Let's check for beta = 1: (x - 1)(x + 1) = n * (x1 - 1)(x1 + 1), with x1^2 - 1 = (n - 1)!
# For n >= 6: both x and x1 are odd, gcd(x-1, x+1) = 2, gcd(x1-1, x1+1) = 2.
# Divide by 4:
#   ((x - 1)/2) * ((x + 1)/2) = n * ((x1 - 1)/2) * ((x1 + 1)/2) !
# Let A = (x - 1)/2, C = (x + 1)/2 = A + 1  (so gcd(A, C) = 1 !!).
# Let a = (x1 - 1)/2, c = (x1 + 1)/2 = a + 1 (so gcd(a, c) = 1 !!).
# Then:
#   A * (A + 1) = D_beta(n) * a * (a + 1)   with gcd(A, A+1) = 1 and gcd(a, a+1) = 1 !!
# WAIT A SECOND!! LOOK AT THAT CLEANEST POSSIBLE EQUATION IN THE UNIVERSE:
#   A * (A + 1) = D * a * (a + 1),   where gcd(A, A + 1) = 1  and  gcd(a, a + 1) = 1 !!
# Let's factor A and A + 1 completely by taking gcds with D, a, a + 1 !!
# Define:
#   d1 = gcd(A, D),       d2 = gcd(A + 1, D)       => d1 * d2 = D,  gcd(d1, d2) = 1 !!
#     (BECAUSE gcd(A, A+1) = 1, NO PRIME CAN DIVIDE BOTH d1 AND d2 !!
#      SO D MUST SPLIT AS A COPRIME PRODUCT D = d1 * d2 WITH gcd(d1, d2) = 1 !!)
#   u1 = gcd(A / d1, a),  u2 = gcd(A / d1, a + 1)  => A = d1 * u1 * u2
#   v1 = gcd((A+1)/d2, a), v2 = gcd((A+1)/d2, a+1) => A + 1 = d2 * v1 * v2
# AND:
#   a     = u1 * v1,   with gcd(u1, v1) = 1 (since u1 | A and v1 | A+1) !!
#   a + 1 = u2 * v2,   with gcd(u2, v2) = 1 (since u2 | A and v2 | A+1) !!
# AND ALL SIX POSITIVE INTEGERS (d1, u1, u2) and (d2, v1, v2) HAVE:
#   gcd(d1 * u1 * u2, d2 * v1 * v2) = 1 !!
# WITH THE TWO SIMULTANEOUS LINEAR EQUATIONS:
#   (1) u2 * v2 - u1 * v1 = 1          (since (a + 1) - a = 1)
#   (2) d2 * v1 * v2 - d1 * u1 * u2 = 1  (since (A + 1) - A = 1) !!
#
# HOLD EVERYTHING!! STOP AND STARE AT EQUATIONS (1) AND (2)!!
#   (1) u2 * v2 - u1 * v1 = 1
#   (2) d2 * v1 * v2 - d1 * u1 * u2 = 1,   where d1 * d2 = D_beta(n), gcd(d1, d2) = 1 !!
# ELIMINATE v2 OR u2 BETWEEN (1) AND (2) RIGHT NOW!!
# Multiply (1) by d1 * u1: NOT EVEN NEEDED — VIEW (1) AND (2) AS A 2x2 LINEAR SYSTEM FOR (v2, u1) GIVEN (u2, v1)!!
#   u2 * v2  -  v1 * u1 = 1
#   (d2*v1) * v2 - (d1*u2) * u1 = 1
# DETERMINANT OF THIS 2x2 LINEAR SYSTEM:
#   Delta_sys = - d1 * u2^2 + d2 * v1^2 = d2 * v1^2 - d1 * u2^2 !!
# CRAMER'S RULE:
#   v2 * (d2 * v1^2 - d1 * u2^2) = v1 - d1 * u2   ??? Let's check with SymPy right now!!

d1, d2, u1, u2, v1, v2 = sp.symbols('d1 d2 u1 u2 v1 v2')
sol_cramer = sp.solve([u2*v2 - u1*v1 - 1, d2*v1*v2 - d1*u1*u2 - 1], [u1, v2])
print("  Cramer's rule solution for (u1, v2) in terms of (d1, d2, u2, v1):")
print("   ", sol_cramer)
# Also check d2*v1^2 - d1*u2^2 AND d2*v2^2 - d1*u1^2 !!
expr1 = (d2*v1**2 - d1*u2**2) * (d2*v2**2 - d1*u1**2)
# Substitute d2*v1*v2 = 1 + d1*u1*u2 and u2*v2 = 1 + u1*v1? Let's check identity!
print("  Check (d2*v1*v2 - d1*u1*u2)^2 - (d2*v1^2 - d1*u2^2)*(d2*v2^2 - d1*u1^2):")
id_check = sp.factor((d2*v1*v2 - d1*u1*u2)**2 - (d2*v1**2 - d1*u2**2)*(d2*v2**2 - d1*u1**2))
print("   ", id_check)
