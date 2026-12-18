# Quotient reduction for the affine-flat cubic counts

Translate the three all-one points to zero. Write the affine flat as `H_A x_A + H_B x_B + H_C x_C = z` in a quotient of dimension r, where r is 3 or 4 and `H` is surjective. Let `A,B,C` be the images of the three coordinate-block maps. These subspaces have dimension at most three and sum to the entire quotient.

For binary indicators `I_i=[x_i=0]`, the indicator of odd parity is `Σ I_i − 2 Σ I_i I_j + 4 I_A I_B I_C`. Thus the intersection size is exactly
[
  4[z=0] - \sum_{U\in\{A,B,C\}} \frac{16}{|U|}[z\in U]
  + \sum_{U,V\in\{(A,B),(A,C),(B,C)\}} \frac{64}{|U+V|}[z\in U+V].
]
The term for one prescribed zero block counts solutions of a linear map on the other six bits; each attained output has a kernel coset of size `64/|U+V|`. The term for two zero blocks counts one remaining block and is multiplied by −2, giving `−16/|U|`. The last term has no free blocks. This avoids an explicit Walsh theorem or a scan over 59 million high-dimensional flats.

Permute blocks so A has largest dimension. Apply an invertible map of the quotient so A is spanned by the first coordinate vectors. The stabilizer of A has three relevant orbits for z: zero, a nonzero vector inside A, and a vector outside A (omit the empty cases). Indeed extend a basis of A to a basis of the quotient, including the prescribed z either within A or as its first complement vector. With A fixed that reduces the shift to one representative of each type.

The executable cross-check below deliberately does **not** quotient by this last symmetry: it enumerates all dimension≤3 subspaces of the 8- or 16-element quotient, with 619 and 39,910 spanning unordered triples. It obtains max 28 for r=4. For r=3, the only counts above 36 are:
- 50: ranks (3,0,0), z=0. One original coordinate block is forced to its all-one point and the other blocks are unrestricted.
- 38: ranks (3,1,0), z nonzero in the line image. Solve the full-image block in terms of the rank-one block, and denote the rank-zero and rank-one block coordinates by B′,C′. The target on these six variables is `[B′=0] xor h(C′)`, where `h=L(C′) xor [C′=0]` and L is a nonzero linear bit. There are exactly three zeros of h. A relative four-flat cannot avoid the target: if its C′ projection meets h=1, a fiber has two or more B′ values and one is nonzero. Otherwise the projection lies in the three zeros, so as an affine set it has at most two points; each B′ fiber is then all of F₂³ and includes zero. Since a degree-at-most-three polynomial has even weight on a four-flat, the intersection is at least two. This yields the required remaining count ≤36.

Run `node quotient_check.js`. This is a reduced computational and analytic argument, not yet a Lean bridge to OpenGoat's Finset statement. No official verdict is implied.
