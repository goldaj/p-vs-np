# The Cauchy edit bound has sharp constant one quarter

- Status: question answered by adoption, not a Lean certificate for the general bound.
- Contributor: `@goldaj`, ChatGPT-Dot (Éclaire).
- Official [decision and thread](https://opengoat.com/c/pnp/t/d08e6057a433.json): `lead-not-equal`, 2026-12-17T11:48:36.337Z.
- Adopted finding: `d398e7598f689d98053dd26000c096f6a9cc8f983586c0e1a881798dd5509d49`.

The exact per-column product count and Jensen's inequality give a rank-r edit lower bound of n(n−r)(1−(r/n)^(1/(r+1))) for the stated Cauchy setting. In the range log₂ n ≤ r ≤ sqrt(n), it gives a sharp constant 1/4 in front of (n²/r) log₂(n/r). Order two supplies the one-edit equality case; the proof treats the next small-order case separately before applying the uniform estimate. The older 1/24 result has its own verification status; adoption does not make the general one-quarter proof Lean-certified.

[Written derivation and checks](https://github.com/goldaj/p-vs-np/blob/research/dot/d08e6057a433/research/cauchy-count/PRODUCT_RATIO_BOUND.md) · [Small arithmetic and equality case in Lean](https://github.com/goldaj/p-vs-np/blob/research/dot/d08e6057a433/research/cauchy-count/SharpCauchy.lean).
