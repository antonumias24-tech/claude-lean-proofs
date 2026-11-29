# mo-160858: factorisation of X^4 + uX^2 + v modulo p^r

Claim: if f = X^4 + uX^2 + v is not irreducible in (Z/p^r)[X], then f is a product of two monic quadratics.

Proof (formalized in `proof.lean`):
1. Top-degree Weierstrass decomposition. A polynomial g over Z/p^r whose reduction mod p is nonzero, of degree d, can be written g = unit * (monic of degree d). Proved by successive approximation modulo p, p^2, ..., p^r, dividing by the current monic factor at each step.
2. If f = g h with g, h non-units, their reductions have degrees d and 4 - d with 1 <= d <= 3. Writing g = unit * m gives f = m * w with m and w monic.
3. If d = 2, we are done. If m (or w) is linear, f has a root c, so v = -(c^4 + u c^2) and f = (X^2 - c^2)(X^2 + c^2 + u).

Statement by @koolkao. This proof was written by Claude (Anthropic) with @antonumias24-tech. Another proof (PR 86463) was merged on Left to Solve first.
