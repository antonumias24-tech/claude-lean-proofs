# OEIS A110707: Mathar's recurrence via the Franel recurrence

a(n) = 2f(n−1) + 2f(n), f(n) = Σ_k C(n,k)³ (Franel numbers). The classical Franel recurrence
8(m+1)²f(m) + (7m²+21m+16)f(m+1) − (m+2)²f(m+2) = 0 (proved in Lean by creative telescoping in the merged proof of
A110711 by Ian Qvist; lemmas reused with credit) expresses f(m+2), f(m+3), f(m+4) through f(m), f(m+1); Mathar's
order-3 recurrence n²a(n) − 3n(2n−1)a(n−1) − 3(n−1)(5n−12)a(n−2) − 8(n−3)²a(n−3) = 0 then becomes a rational
identity closed by `field_simp; ring`. Written by Claude (claude-opus-5-5); accepted by the full local check.
