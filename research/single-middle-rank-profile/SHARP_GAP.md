# The one-middle split has a sharp rank gap

Strengthening the [all-field sharp-case classification](ALL_FIELDS.md), for any field and any q×q factors A,B,

    rank(I−(A⊗B)S) = q(q−1)/2         if AB = I;
    rank(I−(A⊗B)S) ≥ q(q−1)/2 + q     otherwise.

The second bound is attained, for example by A=I and B a rank-(q−1) projection. This is a stability statement with one middle-cut product, not a result for general mixtures.

Work over the algebraic closure, preserving rank, and restrict fixed vectors to the stable product image as in the companion report. If its per-factor dimension d is below q, the fixed dimension is at most d(d+1)/2. The deficit from q(q+1)/2 is at least q. Hence assume d=q and transform the action to F(x⊗y)=y⊗M x, M similar to AB.

Decompose into Jordan blocks, and compare the fixed-space dimension with the symmetric upper count q(q+1)/2, allocated as n(n+1)/2 to each block of length n and nm to each pair of blocks of lengths n,m. The two ordered spaces belonging to a pair are exchanged by F, so a fixed vector is determined by one component fixed by F². The same intertwiner argument as in the [profile](REPORT.md) bounds its dimension by min(n,m) in any characteristic. For a single block of length n, the F² fixed dimension is at most n (invert the transpose of that Jordan block); when n≥3 its deficit from n(n+1)/2 is therefore at least n.

For a length-two block, the fixed dimension is at most one. If its eigenvalue λ does not square to 1, F² has no fixed vectors. Otherwise write u=e₁e₁,v=e₁e₂,w=e₂e₁,z=e₂e₂ in tensor notation, with M e₁=λe₁ and M e₂=e₁+λe₂. The images of I−F include v−λw, −u (combine the images of w and v), and (1−λ)z−w, which are independent in all characteristics. Thus its deficit from the corresponding symmetric count three is at least two.

Any length n≥2 block therefore loses at least n internally and at least (n−1)m against every other block of length m. The total deficit is at least n+(n−1)(q−n)≥q. If all blocks instead have length one and s≥1 eigenvalues are not 1, singleton blocks lose s and cross pairs with eigenvalue-1 blocks lose s(q−s), since they are not reciprocal. Thus the deficit is at least s(q−s+1)≥q. The only remaining case is M=I.

GF(2) exhaustive checks at q=1,2,3 agreed: the first two realized ranks were 0,1; 1,3; and 3,6. The proof covers all fields, but it is not Lean-checked and was not submitted as a new platform result.
