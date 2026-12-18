# No odd-characteristic dependence at 9+9 or 9+10 supported masks

Scope: normalized local Pfaffian signatures, zero cross-shore skew, fixed supports, arbitrary interleaving, and ordinary flattening. At these support counts neither arrangement yields an odd-characteristic rank change. Thus if one shore has nine masks the other would need at least eleven. This file does not decide 10+10, 9+11, or a wider claim.

## Shape reductions

The [five-wire theorem](FIVE_WIRE_TEN_MASK_BOUND.md) handles shores with at most five active wires and up to ten masks. The [star formula](STAR_CROSSING_RANK.md) handles true stars of all widths. For the other shapes, each edge is a supported two-mask and every four-mask with exactly one graph-perfect matching is forced. Disconnected support counts multiply. Two useful exact restrictions:

- No higher masks implies the skew matrix has rank two, by the pivot four-Pfaffian relation. Nonisolated graph components then give one complete multipartite graph.
- A unique supported four-mask S is incompatible with a larger active shape if all the other four-masks vanish. The S block is invertible. For any external wire, the four replacement Pfaffians apply the four-dimensional wedge-with-skew-form linear map to its cross-vector. That map is invertible (equivalently, its matrix is the nonsingular Pfaffian adjugate of S, up to signs). All four vanish, so all cross-entries vanish. Any remaining outside edge would then give a second nonzero four-mask by pairing it with an edge in S. Thus at most four active wires. If all four-masks vanish, no larger mask can be supported by the same rank-two relation.

Keeping connected graphs only when empty + edges + forced fours does not exceed the target, and using these restrictions in the high-edge cases, gives the following non-star banks. Four-masks with >1 possible matching need not be nonzero.

| Local masks | Active wires | Shapes | Labeled bank size |
|---|---:|---|---:|
| 9 | 6 | K2,4; four-leaf star extended at one leaf; two disjoint three-vertex paths | 15+120+90 |
| 10 | 6 | double star with two leaves per hub; triangle with three pendants at one vertex; K3,3; K1,1,4; separate edge with four-path or cancelled four-cycle | 90+60+10+15+180+45 |
| 10 | 7 | separate edge with four-leaf star | 105 |

For nine masks the connected graph bounds can be checked by the forced-four census; for ten masks the connected search with 6–8 active vertices and up to seven edges leaves only the extended star (nine masks), the double star and the triangle with pendants. The latter two have only the listed uniquely matched fours and no six-mask support. The high-edge connected possibilities follow from the preceding restrictions; more vertices already exceed the edge budget or give true stars. For nine disconnected masks the only factorization is 3×3; for ten it is 2×5. The latter is a separate edge times a four-path, a cancelled four-cycle, or a four-leaf star. These classifications are necessary; the exact comparison below can include relaxed cases.

## Independent census

Rotate an anchor of the nine-mask shore first (even supported parity preserves inversion signs). This gives 55 anchored left supports: a K2,4 hub, an extension-tree hub, or one disjoint path center as anchor. Project each left mask to the XOR of right-prefix bitsets determined by the interleaving; against a right mask the phase is the parity of the bitset intersection. Unit-pivot on the empty pair and subtract the empty row. The remaining matrix is −2 times a binary matrix. Fraction-free elimination returns the rational rank and one maximal-rank minor. If that chosen minor is a power of two, the rank is retained over every odd field. Integer operations here are exactly representable in JS for these matrices (minor sizes and intermediate products are bounded well below 2^53).

- [9+9 script](nine_nine_census.js): 5,717,250 comparisons. Chosen absolute minors: 1: 2,530,664; 2: 2,186,879; 4: 899,513; 8: 89,782; 16: 10,412.
- [9+10 script](nine_ten_census.js): 14,737,800 comparisons. Chosen absolute minors: 1: 6,087,896; 2: 5,629,140; 4: 2,552,472; 8: 424,857; 16: 38,299; 32: 5,136.

The second histogram can change with row/column ordering because the algorithm picks one maximal minor, not all of them. The case counts and odd-unit result are independent of that choice in these two runs. Execute each script with Node. These are mathematical checks with reproducible code, not a Lean certificate, OpenGoat submission, or credited points.
