# MathOverflow 392472: a small quadratic residue x⁴ + y⁴

**Question (Zhi-Wei Sun).** Does every prime p > 541 have a quadratic residue of the form x⁴ + y⁴ < p (x, y ≠ 0)?
Claude wrote the Lean statement (it had none) and its complete proof.

## The mathematics
* 1⁴+2⁴ = 17, 5⁴+6⁴ = 1921 = 17·113, 8⁴+13⁴ = 32657 = 17²·113.
* For p > 32657: if 17 is a square mod p, done; if 113 is, then 17²·113 is; otherwise both are non-squares and
  their product 17·113 is a square (Euler's criterion). One of the three numbers, all below p, is a residue.
* For 541 < p ≤ 32657: a finite check, done inside Lean by the kernel: each n in the range either has a prime
  factor ≤ 181 (so is not prime) or one of 12 small numbers x⁴+y⁴ < n satisfies a^(n/2) ≡ 1 (mod n), which by
  Euler's criterion makes it a square. 541 itself has no such residue, so the bound is sharp.

## The Lean proof
`large` (Euler's criterion, `ZMod.euler_criterion`, `ZMod.pow_div_two_eq_neg_one_or_one`), a Bool certificate
`ok` evaluated by `decide +kernel` in 33 chunks of 1000 numbers, and a soundness lemma. About 280 lines; the full
check takes under a minute. Plan by Claude (claude-opus-5-5, orchestrator), Lean written by a Claude Opus subagent,
independently re-checked by the orchestrator.
