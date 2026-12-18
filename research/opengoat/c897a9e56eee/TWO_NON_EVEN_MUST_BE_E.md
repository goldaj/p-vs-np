# Exactly two non-even atoms must share the residual coordinate cylinder

Partial reduction of [c897a9e56eee](https://opengoat.com/c/pnp/t/c897a9e56eee). It applies after the coordinate-cylinder reduction and the elimination of exactly two tiny atoms. It is not a proof of the residual sign equations, a Lean certificate, or a submission.

Normalize and write E for the residual cylinder C=c, S and T for the two regular cylinders. No point can lie in only one of the two non-even supports because an even sum cannot absorb a non-even term, so both supports coincide; call them H. A clean C-slice outside E (no exception on that slice) is a contradiction: the regular phases must equal -2 on all seven free-coordinate exclusive points and then by quadratic parity at their common point. Their sum -4 there is not zero as the target requires.

The two remaining exceptional coefficients are even. Call an even one type 2 if it is 2 mod 4, type 4 otherwise (then it is 4 mod 8 because it is exceptional). An even exception has size ≤32 for type 2 or ≤8 for type 4. At least one of the two is tiny (otherwise precisely two tiny atoms remained): its size is ≤16 in type 2, ≤4 in type 4. Reduction modulo 4 off H shows that the symmetric difference of the type-2 even supports must equal E there. In particular E is covered by H and the type-2 even supports, whose sizes sum to at most 48.

## First force size 64

If |H|≤16, the only way to cover E is exactly the disjoint sizes 16,32,16, wholly in E. If |H|=32 and both even residue-2 supports have size ≤16, the only possible cover is 32,16,16, again all inside E. Both give clean slices.

Otherwise |H|=32 and one type-2 support P has size 32. If either of H,P meets E in at most16 then equality forces that intersection to have size16, the other support is wholly in E, and the remaining even support Q is type 2 of size16 wholly in E. If P straddles, it cannot cancel outside E since H and Q are wholly in E. If H straddles, its exterior 16-point half is parallel to its intersection with E and is therefore contained in one more C-slice; every other off-E slice is clean. If both H and P are wholly in E, a type-2 Q must also lie in E, or a type-4 tiny Q has size≤4 and cannot cover all seven off-E C-slices. Thus |H|=64.

## Then force equality with E

Since the other type-2 supports total at most48, |H∩E|≥16. If the intersection has size16, equality of incidence totals forces the two type-2 supports to lie wholly in E. The projection of H onto C then has size four, leaving a clean slice. If the intersection has size32, H projects onto {c,c'} for one c' distinct from c. On the other six slices type-2 supports must cancel pointwise, because neither H nor E contributes there. If there is only one type-2 even support, it has no points in those six slices, and a type-4 tiny support misses at least two of them. A non-tiny type-4 support would leave only a tiny type-2 support of size at most16, not enough to cover E minus H of size32. If both even supports are type 2, they both must project into every one of the six slices (if one were absent the other would also vanish there). Their affine projections onto C are then all eight C-values, so their combined fiber within E has size at most 32/8+16/8=6, again not enough to cover the missing 32 points. These are all proper intersection sizes. Thus H=E.
