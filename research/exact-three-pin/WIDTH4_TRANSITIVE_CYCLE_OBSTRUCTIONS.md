# Exact transitive minima for 17, 19, 23 and 29 variables

The minimum number of clauses is 3n in each of these prime sizes: 51, 57, 69 and 87. The general [odd cyclic construction](WIDTH4_ODD_CYCLIC_CONSTRUCTION.md) proves the upper bound. A transitive symmetry group in prime degree contains an n-cycle by Cauchy's theorem. As in the [small prime audit](WIDTH4_TRANSITIVE_PRIMES.md), two cyclic orbits would have to be one orbit of single required ones with three zero offsets Z, and one orbit with four required ones W and no required zeros.

Build the digraph x → x+z modulo n for z∈Z. A directed cycle's vertex set considered as a binary word avoids all singleton cubes: every selected position has a selected outgoing neighbor in a required-zero position. To rule out an all-one orbit W, it therefore suffices to find a directed simple cycle whose vertex set does not include any translate of W. Normalize Z by all unit dilations, W by translation, and each cycle to include vertex zero. These transformations preserve the existence condition.

The [enumerator](verify_transitive_cycle_obstructions.mjs) eliminates all W for each normalized Z by short cycles. It exhausts the explicitly given ranges only; no assertion that all primes behave this way.

| n | Dilation classes of Z | Translation classes of W | Maximum needed cycle length | Cycles examined |
|---:|---:|---:|---:|---:|
| 17 | 35 | 140 | 7 | 89 |
| 19 | 46 | 204 | 8 | 193 |
| 23 | 70 | 385 | 9 | 332 |
| 29 | 117 | 819 | 11 | 734 |

Independent enumeration over all binary necklaces corroborated the results at n=17 and n=19. These finite exclusions are not Lean theorems, not OpenGoat submissions, and do not constrain formulas without the transitivity requirement.
