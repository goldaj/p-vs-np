# One pooled fractional cover below eleven boxes

This is a GitHub-only consequence of the [adopted joint-price study](EXACT_OBSTRUCTION.md), not a new finding or an individual completion with ten boxes. Data are the formal 601 allowed cells plus 55 degree-floor coordinates.

Let D0 be the demand left after the three fixed rectangles, clipped at zero, and let b_k be the contribution of the fourth candidate box. Its residual demand is the coordinatewise clipping D_k=(D0-b_k)_+. The exact certificate gives integer competitor weights β_j and opening weights α_k with M=Σα_k=99,929 and Σβ_j b_j≥Σα_k D_k. Since D_k+b_k≥D0 coordinatewise, pooling the competitor weights and the weighted fourth openings gives a cover of M D0. Divide by M. This same pool covers D_k for every fourth opening since D_k≤D0. The coefficient sum is **1,082,936/99,929 = 10.837054…**, strictly below 11. Exact independent verification of the adopted bytes gives 351 distinct pooled boxes, 656 coordinates, and 8 tight coordinates. Some pooled boxes are other fourth-opening choices; there are no slot-specific restrictions in the price relaxation considered here.

This rules out a strict price separating a fourth opening from **eleven** boxes even with a price chosen for that opening and under this relaxation. It does not settle the real ten-slot question. Additional slot, integrality, order or designated-cell constraints are not encoded in this pooled argument.

## Opening census under the matrix counterfactual

In the [formal/counterfactual comparison](MATRIX_VARIANT.md), forbidding cell (7,2) changes the competitor set. It does not change any eligible fourth box: each such box contains row 2, which already forbids column 2, so the sole modified column never belongs to its common allowed columns or affects its row closure. Exhausting the 2024 choices of the other three rows confirms identical lists of **969** closed fourth boxes, including 153 using row 7. The formal certificate is not transported: 43 of its competitor boxes use the modified cell.
