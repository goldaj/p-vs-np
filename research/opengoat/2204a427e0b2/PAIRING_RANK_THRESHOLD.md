# Sharp support-pairing threshold for odd-characteristic cut rank

Consider the same normalized zero-cross-skew Pfaffian signatures as in [the fixed-support witness](FIELD_DEPENDENT_CUT_RANK.md). On the spans of the supported masks, let rho be the binary rank of the inversion pairing. Quotient both sides by the radicals of that pairing. The resulting two spaces have dimension rho and the pairing is nondegenerate, so it is the standard dot product in dual bases. Merging duplicate rows and columns leaves a submatrix of the Sylvester Walsh matrix of size 2^rho. The supports are held fixed across the fields in all comparisons.

**Analytic threshold.** If rho ≤ 3, every nonzero minor of the full 8-by-8 Walsh matrix is a signed power of two. For orders 1–4, subtract the first row from all other rows, giving divisibility by 2^(k−1); Hadamard’s norm bound k^(k/2) then leaves only powers of two. For larger orders, Jacobi’s identity expresses the absolute determinant as 8^(k−4) times the absolute complementary minor, because H inverse is H/8 and |det H|=8^4. A smaller Walsh matrix embeds in this one. Thus the rank is independent of every odd characteristic.

If either shore has at most four modes, its local Pfaffian support lies in the even-parity subspace of dimension at most three. Therefore the five-plus-five witness is minimal in **both** shore sizes and needs at least ten wires total for this effect. Its supported pairing has rho=4: the upper bound follows from even parity on five modes and the lower bound from actual field dependence.

**Which odd primes matter at rho=4?** The [exact enumerator](walsh_d4_minors.js) checks minors of sizes at most eight in the 16-by-16 matrix. Affine row transformations permute column labels and multiply columns by signs. The program uses translations and elementary transvections to enumerate row orbits and considers all column subsets for each representative. Absolute determinants by order are:

| Order | Row orbits | Absolute determinant values |
|--:|--:|--|
| 0 | 1 | 1 |
| 1 | 1 | 1 |
| 2 | 1 | 0, 2 |
| 3 | 1 | 0, 4 |
| 4 | 2 | 0, 8, 16 |
| 5 | 2 | 0, 16, 32, 48 |
| 6 | 3 | 0, 64, 128 |
| 7 | 3 | 0, 256, 512 |
| 8 | 4 | 0, 1024, 2048, 3072, 4096 |

The complementary identity for orders greater than eight multiplies by 16^(k−8), introducing no odd prime. Thus **3 is the only odd characteristic that can alter rank for rho≤4**, and the existing five-plus-five witness realizes it. This last assertion uses the enumerated determinant spectrum, while the rho≤3 bound and ten-wire minimality are analytic. Neither result has been submitted to OpenGoat or formalized in Lean.
