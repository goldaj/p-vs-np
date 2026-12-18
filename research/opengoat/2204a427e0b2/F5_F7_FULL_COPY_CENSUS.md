# Full finite-field checks beyond GF(3): support-forest normalization

The six-wire faithful native three-color copy obstruction now also holds over GF(5) and GF(7), with independent GL4 per port and any external wire order. This is a finite-field, exact CPU computation, not a Lean certificate, venue submission, or characteristic-wide result. The basic chart, adjacent exclusions, and decomposable-axis test are as in [the GF(3) census](F3_FULL_COPY_CENSUS.md).

For each of 2^15 supports of the skew coefficient matrix, choose the lexicographic spanning forest. Under diagonal wire scalings e_1→d_i e_1, a coefficient M_ij scales by d_i d_j; the Pfaffian signature scales accordingly on every subset. This preserves matchgate membership and faithful two-bit block embeddings, because the wire scalings are invertible transformations within the existing ports. Fix a root scale and solve along the forest to make every tree edge one. All other nonzero entries can be enumerated independently. The 460,728 forest-normalized GF(3) charts independently recheck the raw 14,348,907 GF(3) negative result, and 29,979,500 such GF(5) charts give zero admissible signatures.

A further safe reduction uses the remaining root scale t once per component. It acts by t and t⁻¹ on the two tree-color classes respectively. If a component has a within-class chord (exactly when it is a nonbipartite component), choose the first such chord. Its coefficient is multiplied by t² or t⁻², so it may be set to either 1 or a fixed nonsquare according to its square class. Chords in opposite tree-color classes are unchanged. Enumerating all remaining nonzero coefficients after this choice covers every orbit. With e edges, c components, and b nonbipartite components, this gives (q−1)^(e−6+c)/((q−1)/2)^b representatives per support, counted independently by graph enumeration. The output also matches the unreduced GF(5) conclusion.

| Field / normal form | Charts tested | All-port-rank-three filters at the four interleavings | Passing axis test |
|---|---:|---|---:|
| GF(3), forest | 460,728 | 165 / 159 / 165 / 165 | 0 |
| GF(5), forest | 29,979,500 | 305 / 243 / 305 / 305 | 0 |
| GF(5), forest and square classes | 15,003,316 | 181 / 159 / 181 / 181 | 0 |
| GF(7), forest and square classes | 203,926,224 | 197 / 159 / 197 / 197 | 0 |

For interpretation: when the full multilinear rank triple is (3,3,3), the presence of three independent product vectors in even one two-port support is also sufficient for copy equivalence. Expand in those three product axes; coefficients on the other port are independent by its rank, and the other two port ranks force independence of each factor family. Our negative result uses only the necessary direction.

Reproduce with g++ -O3 -std=c++17 -Wall -Wextra -Werror -DMODULUS=7 forest_square_charts.cpp -o census, then run ./census. The unreduced forest source also accepts -DMODULUS=3 or 5. Raw outputs and exact sources are in this directory. Sources SHA-256 eb58d189ed0937dae3c29ee9f0f2a1776e5fb89031cd41766ce7115b9d68522e and aef0605695453e6ec65e79282a23da84984ee1766379651e531b575ad159fce8; corresponding recorded outputs 0fe21531f35db728a7c09e825b4d0e6ada21ebde263ccb9bf74949b30c601614 and 3a0c0b8a0c304edf44eb417c7e457c697a4f7c09a778955700824e5266d110f8.
