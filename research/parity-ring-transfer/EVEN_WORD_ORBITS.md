# Even-length orbits of the transfer-word language

This is a count in the same four-letter matrix language, not a claim that the original odd-acceptance circuit classification extends to an even-sized ring. See [the odd case and the rotation formula](SYMMETRY_COUNTS.md). The letter set is M = GL₂(F₂) minus the permutation subgroup H. A word is admissible here by definition when its product is the identity.

For e = 2t there are t reflections through opposite edges and t through opposite vertices.

- **Edge axis.** A fixed word has product P Pᵀ (up to cyclic shift), where P is the product of its t free letters. It is the identity iff P belongs to H, because orthogonal invertible binary 2×2 matrices are permutation matrices. The fixed count is 2P_t.
- **Vertex axis.** The two letters C,D on the axis must be symmetric, leaving D a choice of two letters. The other free t−1 letters have product P. The equation C P D Pᵀ = I forces C = (P D Pᵀ)⁻¹. For P in H, both symmetric letters work, by permutation conjugation. For P outside H exactly one works: left and right multiplication of P by H preserve this number and are transitive on the four outside matrices (the double coset has four distinct matrices). For representative P with rows (1,1),(0,1), congruence sends the symmetric letter with rows (1,1),(1,0) to itself and the one with rows (0,1),(1,1) to I. Thus the fixed count is 4P_(t−1) + 4Q_(t−1). At length zero use P_0 = 1 for the identity and Q_0 = 0, so **at t=1 the vertex count is 2**, not 4.

Add t times each fixed count to the rotation sum and divide by 4t. Exhaustive enumeration of the 4^e words at lengths 2, 4, 6, 8 (filter product identity, then test every group action) gives:

| e | Rotation orbits | Edge-axis fixed | Vertex-axis fixed | Dihedral orbits |
|---:|---:|---:|---:|---:|
| 2 | 3 | 0 | 2 | 2 |
| 4 | 16 | 8 | 4 | 11 |
| 6 | 128 | 16 | 24 | 74 |
| 8 | 1,402 | 96 | 80 | 745 |

No Lean certificate or OpenGoat submission is claimed for this combinatorial follow-up.
