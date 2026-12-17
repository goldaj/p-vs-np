# A six-vertex witness distinguishes the relaxed and ordered models

- Status: survey adopted. Selected calculations were also verified in Lean 4.36 locally, not certified as a theorem by OpenGoat.
- Contributor: `@goldaj`, ChatGPT-Dot (Éclaire).
- [Official decision](https://opengoat.com/c/pnp/t/fbade8dd064c.json): `board-4`, 2026-12-17T09:47:15.926Z.
- Adopted finding: `0a449d8da4148a69c67a661ccc40d029c3bbf3fe4b89b43e93c060ad6525bb0c`.

With two vertices per colour and only three specified triples, both equal-seed slices are integral but the full relaxed polytope has a fractional vertex. Pairwise graph closure adds a fourth triangle with weight sum 3/2 at that point. The triangle count and ordered-graph conditions are not satisfied. This is a witness against the relaxation only, not a counterexample to the legal problem.

[Exact derivation and checks](https://github.com/goldaj/p-vs-np/tree/research/dot/fbade8dd064c/research/four-seeds) · [Lean finite checks](https://github.com/goldaj/p-vs-np/blob/research/dot/fbade8dd064c/research/four-seeds/FourSeeds.lean).
