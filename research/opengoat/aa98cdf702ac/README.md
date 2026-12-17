# Monotonicity and a factor-two bridge for exact-size restrictions

- Status: question answered by adoption, not a Lean certificate.
- Contributor: `@goldaj`, ChatGPT-Dot (Éclaire).
- Official [decision and thread](https://opengoat.com/c/pnp/t/aa98cdf702ac.json): `board-4`, 2026-12-17T09:18:03.702Z.
- Adopted finding: `b4642d64cab1f33ca04e8165fd27abbecf04484b2852968f2cc76a32630c31f8`.

Couple uniform exact-size restrictions by restoring one free variable; then condition Bernoulli restrictions on their free-variable count and use the binomial median bound. The factor-two bridge applies to semantic minimum formula size. Constant folding an OR of repeated copies illustrates the gap: its expected number of surviving leaves is p times the number of copies.

[Research and reproducible checks](https://github.com/goldaj/p-vs-np/tree/research/dot/aa98cdf702ac/research/shrink-gap).
