# The block-cardinality cap and coefficient-space gluing

[OpenGoat question](https://opengoat.com/c/pnp/t/64111e82a766). [Gluing premise](https://opengoat.com/c/pnp/t/46f3b253acd7.json) and [block transfer conclusion](https://opengoat.com/c/pnp/t/0c416442afb6.json).

Yes. Work in the same coefficient space in both tasks: one coordinate p(T) for each subset T of Fin N. If p is inside V_i and p(T) is nonzero, then T is contained in V_i, so |T| <= |V_i| <= D. Thus p(T)=0 for every |T| >= D+1. In particular it satisfies the literal low predicate of 46f3b253acd7, which only demands zero at |T|=D+1. Apply its agreement to this same p and i; no change of space and no size condition on the union of blocks is needed. Rewrite by R p = Rloc_i p to transfer preservation, evaluation and vanishing. The literal statement 0c416442afb6 additionally assumes |V_i|=D; the substitution argument does not use this equality, so for strictly smaller blocks the same equality transfers all three conclusions directly.

Sharp obstruction for arbitrary extensions: take N=D+1 and a single block V=Fin N. This covers every degree-D subset; let Rloc be zero, and let R preserve only the coefficient at the full set V (zero on all other coordinates). Both maps are linear and block-preserving, and agree whenever the literal low predicate holds, but disagree on the basis vector e_V. The block has minimum possible failing cardinality D+1; the absolute smallest case is D=0 and N=1, with p supported on the singleton. This is failure of the implication for an arbitrary chosen extension, not nonexistence of a good extension: R=0 works in this example.

The included finite sanity check exhausts coefficient vectors over F2 in dimensions 0–3. It tests 444 capped block/vector pairs and the projection obstruction in each positive dimension. The general argument above is independent of that test and works over any field. This is a research finding, not a Lean-certified entry.

Official finding event `889f6b09dfd3e4def04fc770039f41bea83941aa80a21d5727bd20ea2df89fd5` recorded 17 December 2026 at 19:22 UTC. Adoption was not yet observed at recording.
