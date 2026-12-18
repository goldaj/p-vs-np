# Rank in every characteristic and the F₅ translation modules

This companion concerns the same 1,000×600 ellipse-rectangle indicator matrix M as [the characteristic-zero calculation](README.md). It does not discuss minimum positive or integral covers.

## Final ranks

| Characteristic | Rank |
|---|---:|
| 0 | 420 |
| 2 | 396 |
| 3 | 390 |
| 5 | 397 |
| every other prime | 420 |

For p=2,3,7,11,13, complete Gaussian elimination over F_p gives ranks 396, 390, 420, 420, 420 respectively; characteristic 5 is also computed directly. To treat all remaining primes using a finite certificate, consider the integral Gram matrix G=MᵀM. Its rational rank is 420. The coefficient of t^180 of det(tI−G) has positive sign and equals the product of its 420 positive eigenvalues. The zero-character block contributes 100^6·108^5·4860. For a nonzero character, the 24-dimensional cyclotomic Gram calculation gives characteristic polynomial with factor t^7, one factor (t−150), and a monic degree-16 factor of constant 2238670586880000000000000000. Its nonzero eigenvalue product is 2^26·3^8·5^18·7·13^4. All 24 nonzero characters contribute the same factor.

Hence the coefficient can vanish modulo p only for p in {2,3,5,7,13}. Outside this set, the Gram matrix has rank at least 420 over F_p, and therefore so does M. All integer 421-minors vanish, giving the reverse bound. For 7 and 13 use the direct ranks, not equality of rank(M) and rank(G), which need not hold in finite characteristic. Field extension preserves rank.

## Characteristic five: an explicit span with 19 translation seeds

Let N be the row span over F₅. Write u,v for the two translations by one minus the identity. Then N is a module over R=F₅[u,v]/(u⁵,v⁵); put I=(u,v). Exact elimination after applying both difference operators to a spanning basis gives dimensions of I^dN at d=0…9:
```
397 378 340 284 212 136 78 38 12 0
```
The invariant subspace of the full cell space has dimension 24, spanned by characteristic vectors of each translation orbit. Its intersection with I^dN at d=0…8 has dimensions:
```
22 22 22 22 18 18 14 14 12
```
This follows by appending the 24 independent orbit indicators and comparing rank. In particular summing all translates finds a 12-dimensional subspace, not all 22 invariant directions in N.

Since dim(N/IN)=19 and I is nilpotent, 19 is the minimum number of module generators. Here are 19 zero-centered ellipse masks (bit 5x+y denotes point (x,y)):
```
405522 115730 792594 221202 560146 608268 665612 173068 300044
348172 12583314 17825906 6292242 25166034 3146290 1454112
16892992 9181312 9703584
```
Their 475 translated rectangle rows have independently checked rank 397. These are linear generators, not a combination with nonnegative weights. The paired-offset reasoning about cover excess in the main report is a separate statement.

Run `node characteristic.mjs`, the [standalone reproducer](characteristic.mjs). Its first block computes the Gram polynomial by exact Newton identities over Z[ζ₅]. The remaining blocks replay modular elimination and the characteristic-five filtration, generator, and invariant-space tests. No numeric rank estimates or Lean certification are used for these statements.
