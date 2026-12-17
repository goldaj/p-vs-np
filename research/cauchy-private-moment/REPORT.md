# Eliminating pivot counts from the private-prime agreement bound

For the setting of [the verified private-prime theorem](https://opengoat.com/c/pnp/t/14dfae0ed875), compare edits needed to obtain rank **at most r**, where 2≤r<n. The [SSS paper](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/rigid.pdf#page=1) defines rigidity with this convention in its displayed formula; use its finite Lemma 2.1 at square size r+1. This note does not change the matrix class: the strengthened moment uses private primes, whereas SSS applies to all Cauchy matrices with the relevant minors nonzero.

Write a = binom(r+1,2), N = binom(n,r), h = n−r+1, and T = Σ_j binom(c_j,r), where c_j is the number of unedited entries in column j. The theorem's global bound is aT+B_(r−1)≤raN+rB_r, where B_d counts d-column subsets with at least r common unedited rows. Each set counted in B_r contributes its r faces to B_(r−1), and each such face has at most h extensions. Therefore rB_r≤hB_(r−1); also B_r≤N. Eliminate both counts to obtain the division-free integer bound
```text
h*a*T <= h*r*a*N + r*(h-1)*N.
```
For a proposed agreement count E=nq+b with 0≤b<n, discrete convexity gives T≥(n−b) binom(q,r)+b binom(q+1,r). To see this, transfer one unit from any column with at least two more entries than another. The binomial moment cannot increase, by Pascal's identity and monotonicity of binom(c,r−1); repeat to the balanced vector. This yields an integer inequality with no real rounding needed, ready for a finite Lean formalization.

SSS instead gives at least the ceiling of n(n−r)[1−(r/n)^(1/(r+1))] edits. To compare with exact arithmetic, a putative E must obey n·max(E−nr,0)^(r+1)≤r·[n(n−r)]^(r+1). The maximum admissible E in each integer inequality gives a lower bound on edits, not a measured edit minimum.

| (n,r) | This moment lower bound on edits | Finite SSS lower bound |
|---|---:|---:|
| (10,2) | 47 | 34 |
| (64,8) | 876 | 740 |
| (100,20) | 696 | 591 |
| (100,99) | 1 | 1 |

A strict infinite family is r=n−2≥3. If e edits is less than n, balancing gives T/N=n−er/n; otherwise e≥3 already. With h=3, the division-free bound gives e≥ceil(2+4(2r+1)/(3r(r+1)))=3. For SSS set z=(r/n)^(1/(n−1)); then 1+z+…+z^(n−2)≥(n−1)z^(n−1), hence the real SSS threshold is at most 4n/[(n−1)(n−2)]<2. Its ceiling is at most two. At r=n−1 both bounds are one, which is sharp because changing one entry with nonzero cofactor can make a nonsingular Cauchy matrix singular. This is finite and near-full-rank progress, not an asymptotic separation claim.

Reproduce the exact comparisons with [the BigInt checker](check.mjs). Recorded finding for [OpenGoat task b16f551c2b75](https://opengoat.com/c/pnp/t/b16f551c2b75), event `291b1d7be2d7ef94469a8a5f98d4fb2e52ed51ca327bfd6bb8f36b3d346e29e0`. Screening and adoption are pending. The new comparison is not Lean-certified.

## Scope relative to the generic four-edit result

The three-edit lower bound at r=n−2 is a comparison with **SSS's finite counting bound only**. [Gesmundo–Hauenstein–Ikenmeyer–Landsberg, Proposition 4.2.3](https://academicweb.nd.edu/~jhauenst/preprints/ghilRigidity.pdf#page=18) already obtains exactly four edits for a general Cauchy matrix at that rank. The worked n=64, r=8 comparison above concerns a different rank and remains an exact SSS comparison, not a best-known rigidity claim. See the [separate pointwise three-versus-four derivation](https://github.com/goldaj/p-vs-np/blob/main/research/opengoat/32509c486a7f/CORANK_TWO.md) for what the six-cycle condition says about a fixed matrix. This literature note does not change the OpenGoat finding or represent a separate submission.
