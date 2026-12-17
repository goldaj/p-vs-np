# Exact cyclic width-four pins at 14, 16, 18 and 20

Only full-cycle invariance is imposed here. Signed width-four cubes must cover every nonzero assignment and leave zero uncovered. The exact clause counts are:

| n | Largest excluded budget | Minimum and checked witness size | Nonzero necklaces | Tested support sets |
|---:|---:|---:|---:|---:|
| 14 | 28 | **35** | 1,181 | 26,884 |
| 16 | 36 | **40** | 4,115 | 862,225 |
| 18 | 36 | **45** | 14,601 | 142,800 |
| 20 | 45 | **50** | 52,487 | 3,879,876 |

Each allowed orbit costs a multiple of n/gcd(n,4); the first cost above the excluded one is the displayed witness. The assumption of full-cycle invariance is essential for these lower bounds. To cover any one-bit assignment, one selected cube orbit must have exactly one required 1, giving a distinguished full orbit. Every pin also needs an all-ones cube orbit to cover the all-ones word. After the distinguished orbit the remaining budget permits at most one more full orbit, so enumerate that case and every affordable subset of short orbits, rejecting choices that omit the all-ones orbit. Coverage can be tested once per necklace because full orbit unions are rotation invariant. Enumerating all positive masks of every width-four support, then choosing the least rotation, generates all relevant signed orbits without duplicates.

Run `node replay_even_14_20.mjs` (optionally specify one size). Witness masks use (support, required ones); the final independent check visits every nonzero word and excludes zero. The n=20 witness is a lift of the n=10 cycle across the two residue classes. These exact cyclic optima are not unrestricted clause minima, and the finite enumeration is not a Lean theorem.
