# A subquadratic local ellipse-rank bound in characteristic three

This is a continuation of [fixed-point Frobenius constraints](POINT_FROBENIUS.md). It concerns the local point-versus-ellipse covector incidence rows only. Let (q=3^m) with (mge 2). The rank of those rows over `F_q` is at most
`(4+sqrt(19))^m + (4-sqrt(19))^m = O(q^1.932736)`.
This upper bound is not a classification of the full kernel.

Represent a pair of monomial exponents by two words of length (m) in base 3. Add their digits positionwise (without carries), obtaining a word in `{0,1,2,3,4}` with multiplicities `[1,2,3,2,1]`. The weight read from its leading end is the sum of the two exponents. Cyclic rotation is simultaneous Frobenius on coordinates, with zero kept at zero and a positive (q-1) exponent kept at (q-1). If a rotation begins with 0 followed by any of 0,1,2, even the maximal remaining digit sums give a total at most (4cdot 3^{m-2}-2 < (3^m-1)/2). The low-degree moment and Frobenius therefore place every such **nonzero** monomial in the null space. A coordinate exponent (q-1) cannot occur among these words. The resulting polynomials have individual degrees below (q-1), so they evaluate independently on nonzero covectors: first evaluate at all first coordinates for each nonzero second coordinate, then use that each coefficient in the second coordinate has degree below (q-1).

The number of unmarked exponent pairs is the number of cyclic digit-sum words avoiding 0 followed by 0,1,2, counted with digit multiplicities. For the weighted transition matrix (destination supplies the weight), all nonzero-source rows are identical; its restriction to vectors constant on the nonzero class is `[[0,3],[1,8]]`. Its trace power counts the cyclic words and gives the stated two eigenvalues. The all-zero monomial is not a null constraint, so removing that monomial cancels the subtraction of one in the ambient dimension (q^2-1). The rank upper bound is thus exactly the number of unmarked pairs.

For generic fixed odd characteristic (p), two leading zero digit sums suffice. Simply using disjoint consecutive pairs gives a rank upper bound `q² (1-p⁻⁴)^floor(m/2)` and hence a subquadratic exponent (depending on (p)); the sharper trace above is for (p=3).

## Exact finite checks

The recurrence for the characteristic-three bound is `b[0]=2, b[1]=8, b[m]=8b[m-1]+3b[m-2]`. Independently enumerating digit-sum words and summing their multiplicities gives the same values. For comparison, counting all monomials with *any* rotation of positive total degree below ((q-1)/2) gives stronger finite bounds at these small sizes. Those bounds are not claimed exact ranks.

| m | marker-based upper bound | full Frobenius-union upper bound |
|---:|---:|---:|
| 2 | 70 | 66 |
| 3 | 584 | 542 |
| 4 | 4,882 | 4,434 |
| 5 | 40,808 | 36,218 |
| 6 | 341,110 | 295,686 |
| 7 | 2,851,304 | 2,413,622 |

No Lean certificate or OpenGoat submission is claimed.
