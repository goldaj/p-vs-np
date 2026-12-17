# Reduction to the generated subgroup; two further exact odd lengths

Let D be the three zero offsets of the singleton-positive pin, let g=gcd(n,d1,d2,d3), and set m=n/g. The directed Cayley graph is a disjoint union of g cosets, each isomorphic to the Cayley graph on Z_m with offsets D/g. Every directed cycle stays in one coset. A four-positive support that has a translate in every directed cycle must therefore lie in one coset modulo g. After translating and dividing by g, its property is exactly the same universal cycle property in the smaller graph. Conversely a support that works in the smaller graph lifts to one that works in every coset. Thus each excluded offset triple rules out all of its common-factor lifts, not just its original cycle length.

A second necessary condition can prune primitive triples: following one offset d alone produces a full coset cycle of the subgroup gcd(n,d) Z_n. Every pair of positions of the positive support must then differ by a multiple of gcd(n,d), for each d. With L=lcm over these divisors we require n/L≥4. For example D={3,5,7} at n=105 is immediately excluded even though it has no directed 2- or 3-cycle. This is a necessary condition, not a proof of universal obstruction.

The unchanged [exact certificate method](README.md) also excludes every offset triple at n=57 and n=59:

| n | Offset classes | Short-cycle exclusions | Rejected total | Witness cycles after easy test | Exact minimum |
|---:|---:|---:|---:|---:|---:|
| 57 | 805 | 221 | 805 | 4927 | 171 |
| 59 | 532 | 90 | 532 | 3550 | 177 |

Reproduce with `node certify.mjs`, pinned at [84999084](https://github.com/goldaj/p-vs-np/commit/84999084d4826fc56d2d31eb656d31e74a85759f). This finite cyclic result is not unrestricted and has not been submitted to OpenGoat or formalized in Lean.
