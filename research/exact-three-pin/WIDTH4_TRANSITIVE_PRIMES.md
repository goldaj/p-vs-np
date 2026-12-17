# Exact width-four unique pins with transitive variable symmetry

For 7, 11 and 13 variables, an exact-width-four CNF invariant under a transitive permutation group on its variables needs at least **3n** clauses to have a unique satisfying assignment, and the bound is attained. This is a finite symmetry restriction, not a result about unrestricted formulas.

After bit flips the unique satisfying word is zero; equivalently, work with the cube cover obtained after this normalization and its induced coordinate permutations. A genuinely transitive permutation group in prime degree n contains an n-cycle by Cauchy's theorem. All signed width-four cube orbits under the cycle have size n. Covering a one-hot word needs an orbit with exactly one required one, and covering all ones needs an orbit with exactly four required ones. A two-orbit solution would therefore consist of those two types, with no others. Normalize the required-one singleton to position zero. The [exact enumerator](verify_transitive_width4.mjs) tests all its three-zero choices against all shift classes of four-one masks.

| n | Two-orbit pairs exhausted | Minimum number of nonzero words left uncovered | Three-orbit seeds [ones, zeros] |
|---:|---:|---:|---|
| 7 | 100 | 35 | [1,14], [23,0], [9,18] |
| 11 | 3,600 | 132 | [1,14], [39,0], [9,1028] |
| 13 | 12,100 | 299 | [1,14], [39,0], [65,130] |

The independent direct checks of the three-orbit witnesses enumerate all 128, 2,048 and 8,192 words respectively. Only zero survives. Every variable has degree 12 because the family is cyclic and has 3n width-four clauses. The arithmetic enumerator uses no solver; run `node research/exact-three-pin/verify_transitive_width4.mjs`. These symmetry-constrained bounds are separate from the [unrestricted certificates](WIDTH4_FORMAL_CERTIFICATES.md) and have not been formalized in Lean or submitted to OpenGoat.
