#!/usr/bin/env python3
"""
Step 1 Exploration: Exact Weierstrass models, minimal discriminants, c4, c6, j-invariant,
and Tate's algorithm at p=2 and odd primes for BOTH:
  Model I (raw):    Y^2 = X * (X - (x - 1)) * (X - (x + 1))
  Model II (prim):  Primitive abc triple (x-1)/2 + 1 = (x+1)/2 (standard Frey-Hellegouarch)
"""
import sympy as sp

def weierstrass_invariants(a1, a2, a3, a4, a6):
    b2 = a1**2 + 4*a2
    b4 = 2*a4 + a1*a3
    b6 = a3**2 + 4*a6
    b8 = a1**2 * a6 + 4*a2*a6 - a1*a3*a4 + a2*a3**2 - a4**2
    c4 = b2**2 - 24*b4
    c6 = -b2**3 + 36*b2*b4 - 216*b6
    Delta = -b2**2 * b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6
    j = sp.simplify(c4**3 / Delta)
    return {
        "b2": sp.expand(b2), "b4": sp.expand(b4), "b6": sp.expand(b6), "b8": sp.expand(b8),
        "c4": sp.factor(c4), "c6": sp.factor(c6), "Delta": sp.factor(Delta), "j": sp.factor(j)
    }

def vp(n, p):
    if n == 0:
        return 999999
    n = abs(int(n))
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

x = sp.Symbol('x', integer=True)

print("=== MODEL I: Y^2 = X*(X - (x-1))*(X - (x+1)) = X^3 - 2*x*X^2 + (x^2 - 1)*X ===")
inv_I = weierstrass_invariants(0, -2*x, 0, x**2 - 1, 0)
for k, v in inv_I.items():
    print(f"  {k} = {v}")

# Check at (n, x) = (7, 71) and synthetic x with x^2 - 1 = 8! ( wait 8!+1 = 40321 not square, but test local 2-adic x = 1 + 64*k or x = -1 + 64*k )
for label, x_val in [("n=4, x=5", 5), ("n=5, x=11", 11), ("n=7, x=71", 71),
                     ("2-adic test x=65 (v2(x^2-1)=7)", 65), ("2-adic test x=63 (v2(x^2-1)=7)", 63),
                     ("2-adic test x=129 (v2(x^2-1)=8)", 129), ("2-adic test x=127 (v2(x^2-1)=8)", 127)]:
    c4_v = int(inv_I["c4"].subs(x, x_val))
    c6_v = int(inv_I["c6"].subs(x, x_val))
    D_v = int(inv_I["Delta"].subs(x, x_val))
    print(f"  [{label}] v2(c4)={vp(c4_v,2)}, v2(c6)={vp(c6_v,2)}, v2(Delta)={vp(D_v,2)}, c4={c4_v}, Delta={D_v}")

print("\n=== MODEL II (Primitive Frey-Hellegouarch for A0 + B0 + C0 = 0 with A0=(x-eps)/2? Wait!) ===")
# Let eps in {+1, -1} be such that x ≡ eps (mod 4), Wait:
# We have ((x-1)/2) + 1 - ((x+1)/2) = 0, i.e., u + 1 + (-v) = 0 where u = (x-1)/2, v = (x+1)/2.
# Case A: x ≡ 1 (mod 4) => u = (x-1)/2 is divisible by 2^(v2(n!)-2) >= 32 (for n>=8), and v = (x+1)/2 is odd!
#   Wait: v = (x+1)/2: if x = 1 + 64*k, then v = 1 + 32*k ≡ 1 (mod 4)!
#   Then the three coprime integers summing to 0 are:
#     A0 = -v ≡ -1 (mod 4),  B0 = u ≡ 0 (mod 32),  C0 = 1 ≡ 1 (mod 4)!  (Indeed A0 + B0 + C0 = -v + u + 1 = 0!)
# Case B: x ≡ -1 (mod 4) => v = (x+1)/2 is divisible by 2^(v2(n!)-2) >= 32 (for n>=8), and u = (x-1)/2 is odd!
#   Wait: if x = -1 + 64*k, then u = -1 + 32*k ≡ -1 (mod 4)!
#   Then the three coprime integers summing to 0 are:
#     A0 = u ≡ -1 (mod 4),   B0 = -v ≡ 0 (mod 32), C0 = 1 ≡ 1 (mod 4)!  (Indeed A0 + B0 + C0 = u - v + 1 = 0!)
# WAIT A SECOND! UNIFIED FORMULA FOR BOTH CASES!!
# Let eps in {+1, -1} so x ≡ eps (mod 4), i.e., x = eps + 2^(v2(n!)-1) * m (m odd).
# Wait: look at Y^2 = X * (X - A0) * (X + B0):
# In Case A (eps = +1): A0 = -(x+1)/2, B0 = (x-1)/2:
#   Y^2 = X * (X + (x+1)/2) * (X + (x-1)/2)!
#   Translate X -> X - (x+1)/2: roots become (x+1)/2, 0, 1? Wait:
#   Let's check X * (X + (x+1)/2) * (X + (x-1)/2) vs X * (X - (x-1)/2) * (X - (x+1)/2):
#   Replace X by -X: (-X)*(-X + (x+1)/2)*(-X + (x-1)/2) = - X*(X - (x+1)/2)*(X - (x-1)/2) (twist by -1!).
#   Instead, in Case A, take Y^2 = X * (X - 1) * (X - (x+1)/2)? Let's check!
#   Wait: roots 0, 1, (x+1)/2 have differences: 1, (x+1)/2, (x-1)/2!
#   Let's check ALL 6 signs/models of Y^2 = X*(X - A0)*(X + B0)!

A0, B0 = sp.symbols('A0 B0', integer=True)
# Frey curve Y^2 = X*(X - A0)*(X + B0) = X^3 + (B0 - A0)*X^2 - A0*B0*X
# Substitute X = 4*X' , Y = 8*Y' + 4*X':
# (8*Y' + 4*X')^2 = 64*Y'^2 + 64*X'*Y' + 16*X'^2
# RHS = 64*X'^3 + 16*(B0 - A0)*X'^2 - 4*A0*B0*X'
# Subtract 16*X'^2 and divide by 64:
# Y'^2 + X'*Y' = X'^3 + ((B0 - A0 - 1)/4)*X'^2 - (A0*B0/16)*X'
inv_Frey = weierstrass_invariants(1, (B0 - A0 - 1)/4, 0, -A0*B0/16, 0)
print("Standard minimal Frey curve (A0 ≡ -1 mod 4, 16 | B0):")
for k, v in inv_Frey.items():
    print(f"  {k} = {v}")

# Substitute unified Brocard choice:
# Can we choose A0, B0 WITHOUT even knowing eps = x mod 4?!
# WAIT A SECOND!! Look at:
# Y^2 = X * (X + 1) * (X + (x + 1)/2)  vs  Y^2 = X * (X - 1) * (X - (x - 1)/2) !
# Wait: translate X!
# Check Y^2 = X * (X - (x-1)/2) * (X - (x+1)/2)  [call this E_prim^+]:
#   a1=0, a2=-(x), a3=0, a4=(x^2-1)/4, a6=0!
print("\n=== MODEL IIa: Y^2 = X * (X - (x-1)/2) * (X - (x+1)/2) = X^3 - x*X^2 + ((x^2-1)/4)*X ===")
inv_IIa = weierstrass_invariants(0, -x, 0, (x**2 - 1)/4, 0)
for k, v in inv_IIa.items():
    print(f"  {k} = {v}")
for label, x_val in [("n=4, x=5", 5), ("n=5, x=11", 11), ("n=7, x=71", 71),
                     ("2-adic test x=65 (eps=+1, v2=7)", 65), ("2-adic test x=63 (eps=-1, v2=7)", 63),
                     ("2-adic test x=129 (eps=+1, v2=8)", 129), ("2-adic test x=127 (eps=-1, v2=8)", 127)]:
    c4_v = int(inv_IIa["c4"].subs(x, x_val))
    c6_v = int(inv_IIa["c6"].subs(x, x_val))
    D_v = int(inv_IIa["Delta"].subs(x, x_val))
    print(f"  [{label}] v2(c4)={vp(c4_v,2)}, v2(c6)={vp(c6_v,2)}, v2(Delta)={vp(D_v,2)}")

print("\n=== MODEL IIb (twist by -1 of IIa): Y^2 = X * (X + (x-1)/2) * (X + (x+1)/2) = X^3 + x*X^2 + ((x^2-1)/4)*X ===")
inv_IIb = weierstrass_invariants(0, x, 0, (x**2 - 1)/4, 0)
for label, x_val in [("n=4, x=5", 5), ("n=5, x=11", 11), ("n=7, x=71", 71),
                     ("2-adic test x=65 (eps=+1, v2=7)", 65), ("2-adic test x=63 (eps=-1, v2=7)", 63)]:
    c4_v = int(inv_IIb["c4"].subs(x, x_val))
    c6_v = int(inv_IIb["c6"].subs(x, x_val))
    D_v = int(inv_IIb["Delta"].subs(x, x_val))
    print(f"  [{label}] v2(c4)={vp(c4_v,2)}, v2(c6)={vp(c6_v,2)}, v2(Delta)={vp(D_v,2)}, c6/512 mod 4 = {(c6_v//512)%4 if vp(c6_v,2)>=9 else 'N/A'}")
    print(f"    IIa c6/512 mod 4 = {(int(inv_IIa['c6'].subs(x, x_val))//512)%4 if vp(int(inv_IIa['c6'].subs(x, x_val)),2)>=9 else 'N/A'}")
