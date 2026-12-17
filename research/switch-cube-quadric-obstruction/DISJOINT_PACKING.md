# Exact disjoint packing of three-dimensional torus-confined quadrics

For every odd prime power q, the maximum size of a pairwise disjoint family of nonempty zero supports of admissible single quadrics in the three-dimensional torus is **(q−1)/2**. This is packing, not covering. The four fields below q=11 are handled by the accompanying complete finite checker. The argument for all q≥11 is algebraic; it is not formalized in Lean or submitted to OpenGoat.

By the earlier classification all zero sets are coordinate dilations of Q(x,y,z)=a for fixed nonsquare a, with Q=(x+y+z)^2−4yz. Normalize one piece to this form. Global simultaneous sign has no effect; the (q−1)/2 scalar dilations have distinct levels of Q and are disjoint, giving the lower bound. We now show every non-scalar dilation intersects the base whenever q≥11. Permuting coordinates can be achieved by a signed permutation preserving Q: its matrix is A=2I−ss^T with s=(1,−1,−1), and the accompanying diagonal sign matrix commutes with the dilation.

## Four distinct pencil roots

Write D=diag(e,d,f). Since A inverse is (I−ss^T)/2, the trace of A inverse DAD is ed+ef+df and the trace of its inverse is 1/(ed)+1/(ef)+1/(df). Its determinant is (edf)^2. This gives
det(A+λDAD)=−4(1+ed λ)(1+ef λ)(1+df λ).
After homogenizing the two equations with the same constant −a, the fourth factor is (1+λ). If parameters are all distinct and no pair product equals 1, all four roots are distinct. By [Reid, Proposition 2.1](https://mreid.warwick.ac.uk/3folds/qu.pdf#page=36), the complete intersection is smooth. It is geometrically connected by connectedness of complete intersections (alternatively the Koszul sequence gives H^0(O)=k over the algebraic closure), hence geometrically integral, and adjunction gives genus one. At infinity its two nonsingular ternary conics are nonproportional because D is non-scalar, so there are at most four points by Bézout. The [Hasse–Weil bound, Theorem 10.7.1 and Exercise 10.7.9](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch10.pdf#page=31), gives at least q+1−2√q>4 projective rational points for q≥11. An affine one gives the desired intersection; it is on the torus because already Q=a forbids coordinate zero.

## Repeated parameters but not all equal

By a signed permutation take D=diag(e,d,d), with e≠d. Let u=y+z and v=y−z, so Q=x²+2xu+v². Subtract d² times the first equation from the second. At x≠0 this determines u, leaving
v²=(e/d)x²+a(de−1)/(d(e−d)).
If de=1, e/d=d⁻² and any nonzero x allows v. Otherwise projectivization is a nondegenerate conic, hence has q+1 rational points, at most two at infinity and two on x=0. One eligible point exists for q≥5. This reasoning addresses overlap, not a count of the full cover.

## Distinct parameters with a reciprocal pair

Take D=diag(e,d,1/d), where d²≠1. With u=(1−e)/(1−d), v=(1+e)/(1+d), the difference between the two homogeneous ternary forms factors as
Q−Q(D·) = (1−d²)(y−z/d+u x)(y+z/d+v x).
On the first plane z=d(y+u x), the original Q as a binary quadratic in x,y has matrix determinant (1−de)^2−(1+de)^2=−4de ≠ 0. A nondegenerate binary quadratic over an odd finite field represents every value: after diagonalizing, the two shifted scaled square-value sets each have size (q+1)/2 and must meet. In particular it represents a on this plane.

Thus for q≥11 the only disjoint neighbours of the normalized piece are its scalar translates, and all pairwise disjoint packings have size at most (q−1)/2. For q=3,5,7 and 9, enumeration after the same normalization gives exact maxima 1,2,3,4. The F9 nonscalar disjoint pairs mean the large-field structural classification cannot be applied there; they do not increase its packing number.
