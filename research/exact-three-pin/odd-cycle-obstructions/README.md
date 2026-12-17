# Exact cyclic width-four pin minima at twelve additional odd lengths

For n = 9, 15, 21, 25, 27, 33, 35, 37, 39, 41, 43 and 45, the minimum cyclic exact-width-four cover of the nonzero words is **3n**. The previously documented [odd construction](https://github.com/goldaj/p-vs-np/commit/dc3303febac3d5e88790ac8beaee46a6fbbcbeca) gives the upper bound. This proof is about the cyclic variant only; it is not an unrestricted CNF or Lean result.

Every four-position support at odd length has trivial rotation stabilizer, since its stabilizer order divides both 4 and n. Thus every signed pin orbit has cost n, and a cover of cost less than 3n would need exactly two distinct orbits: one singleton-positive orbit to hit weight one, and one all-positive orbit to hit the all-one word.

Normalize the singleton-positive pin's 1 to position zero and let D denote its three zero offsets. A word with support W is missed by that orbit precisely when each v in W has some out-neighbor v+d in W. Every such nonempty support contains a directed cycle; conversely any directed cycle support is missed. Thus the remaining all-positive orbit, with support C, covers all missed words iff every directed cycle in Cay(Z_n,D) contains a translate of C.

The checker enumerates representatives of the zero triples D under multiplication by units (an automorphism conjugating rotations). A directed 2- or 3-cycle rules out four positive pins immediately. Otherwise the checker collects actual simple directed cycles: a seeded walk discards the transient prefix at the first repeated vertex. It validates every resulting cycle against D, then intersects the families of canonical four-subset shapes appearing inside those cycles. An empty intersection is a finite exact obstruction, regardless of how the witnesses were discovered. Every D representative here is rejected.

| n | D classes | Short-cycle exclusions | Rejected total | Witness cycles after the easy test | Exact minimum |
|---:|---:|---:|---:|---:|---:|
| 9 | 10 | 10 | 10 | 0 | 27 |
| 15 | 50 | 41 | 50 | 44 | 45 |
| 21 | 103 | 67 | 103 | 159 | 63 |
| 25 | 102 | 41 | 102 | 310 | 75 |
| 27 | 152 | 83 | 152 | 371 | 81 |
| 33 | 261 | 117 | 261 | 741 | 99 |
| 35 | 260 | 77 | 260 | 978 | 105 |
| 37 | 199 | 54 | 199 | 896 | 111 |
| 39 | 370 | 144 | 370 | 1291 | 117 |
| 41 | 247 | 60 | 247 | 1179 | 123 |
| 43 | 274 | 64 | 274 | 1497 | 129 |
| 45 | 603 | 223 | 603 | 2161 | 135 |

Replay using `node certify.mjs`. The finite computation does not claim that all odd lengths require 3n.
