# A clause- and degree-optimal exact-width-four unique pin on nine variables

**Result.** There is an exact-width-four CNF on nine variables with 20 distinct clauses, only the all-zero satisfying assignment, and maximum variable incidence nine. Among clause-minimal such CNFs, nine is the smallest possible maximum incidence.

## Certificate
Encode the falsifying cube of a clause by a pair `[r,z]` of disjoint bitmasks, requiring ones on `r` and zeros on `z`. Equivalently, put a negative literal at each bit of `r` and a positive literal at each bit of `z`. Bit zero denotes variable one. Each mask pair uses four coordinates.

```text
[[15,0],[22,1],[41,2],[74,4],[133,8],[48,3],[384,17],[272,34],[192,12],[288,68],[320,136],[1,50],[2,100],[4,200],[8,145],[16,290],[32,324],[64,392],[128,273],[256,112]]
```

The exact checker [verify_cap_nine.mjs](verify_cap_nine.mjs) enumerates all 512 assignments, rejects duplicate or malformed cubes, and calculates the degree vector. Its only uncovered word is zero; the degrees are `[9,9,9,9,9,9,9,8,9]`. Run `node research/exact-three-pin/verify_cap_nine.mjs` from the repository root. Discovery used integer optimization, but verifying the construction uses only finite integer arithmetic and does not depend on the optimizer.

## Optimality and scope
The 20-clause minimum follows from the existing [Jamison bound](JAMISON_EXACT_WIDTH_OPTIMUM.md) with `n=9,k=4`: `2^k+n-k-1=20`. Separately, any 20 width-four clauses contain 80 variable incidences, so the maximum degree is at least `ceil(80/9)=9`. The construction attains both bounds. This result is an independent finite certificate, not a resolution of P versus NP or an OpenGoat submission.
