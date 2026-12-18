# Local constraints for ellipse rectangles over odd finite fields

Take the point–external-line indicators of all affine ellipses over F_q, q odd. The earlier [q=5 rank investigation](CHARACTERISTIC.md) concerned the full indicator matrix; here the claims concern two local spaces only, not the global rank or an integral cover.

## Fixed point, in the characteristic of F_q

Identify each line not through p with its nonzero covector η via η(x−p)=1. In the space of covector polynomials of total degree at most D=(q−1)/2, the vectors orthogonal to the ellipse rows through p are exactly the polynomials of degree at most D−1 with zero constant term. Evaluation gives D(D+1)/2−1 independent vectors.

Normalize the ellipse as x²−d y²=1 with d a nonsquare and p=(1,0); the norm-one group is transitive on its points, and any nondegenerate anisotropic binary form is equivalent to a scaled norm. Arbitrary affine changes induce invertible linear changes of normalized covectors. Writing η=(a,b), the line a(x−1)+b y=1 is external iff 2a+1+b²/d is a nonzero square. Indeed set N=a²−b²/d≠0 and use the point on the line proportional to the dual normal plus a multiple of (b,−a); the intersection reduces to whether ((a+1)²−N)/(dN²) is a square, zero included. Thus external covectors are given by free b and nonzero square s, a=(s−1−b²/d)/2, except the fake (0,0).

For positive degree below D, substituting a in any monomial a^i b^j gives b-degree at most 2i+j<q−1; summing over b vanishes by the field power sums. The removed origin contributes zero. At total degree at most D, only a^D reaches b-degree q−1, producing a nonzero moment since its leading coefficient is (−1/(2d))^D and there are (q−1)/2 nonzero squares. The constant moment is −1 in F_q. A dilation about p by a square versus a nonsquare multiplies the degree-D part by opposite signs but leaves the constant unchanged, so a universal zero moment requires both to be zero separately. Invertible linear changes then show the highest homogeneous part vanishes in every direction: its a^D coefficient is evaluation at the image of the first unit vector. A polynomial of degree D<q vanishing everywhere is zero. Finally, polynomials in the claimed null space evaluate injectively off the origin: for every nonzero b use all q a-values, then each coefficient in a vanishes at q−1 b-values, more than its degree. This does not rule out additional unrestricted null vectors.

## Fixed external line, in characteristic 2

Restrict to weights constant on each parallel line of nonzero offset from the fixed line. Exactly two independent weights annihilate all ellipse rows: indicators of square and nonsquare offsets. This classification is invariant under scaling the normal, which may exchange the classes.

Put the fixed line at y=0. Completing squares gives a(x−f(y))²+c(y−h)²=1 with χ(−c/a)=−1 by anisotropy. Projected occupancies are zero, one or two, and are odd precisely at the two tangent levels t₁,t₂ solving c(y−h)²=1, or at no levels. If tangency levels exist, they are nonzero and the external condition at 0 implies χ(t₁t₂)=+1 because the right hand side for x-square is (−c/a)t₁t₂. Conversely choose any distinct same-character offsets t₁,t₂, set h=(t₁+t₂)/2 and c=((t₁−t₂)/2)⁻², and choose a with χ(−c/a)=−1. This realizes that pair. The possible profiles therefore span the even vectors separately on each character class, dimension q−3, proving the dual statement. At q=5 the classes are opposite-offset pairs; at q=7 they are not.

## Finite sanity checks

For q=3,5,7,11,13,17,19, direct point-moment checks gave 0,2,5,14,20,35,44 low-degree monomials as predicted, and the line check found 0,2,6,20,30,56,72 distinct nonzero offset profiles. Example line reproducer (Node.js; no third-party code):

```javascript
for (const q of [3,5,7,11,13,17,19]) {
 const m=x=>((x%q)+q)%q, sq=new Set(Array.from({length:q-1},(_,i)=>m((i+1)**2)));
 const chi=x=>x===0?0:sq.has(x)?1:-1;
 const inv=x=>Array.from({length:q-1},(_,i)=>i+1).find(v=>m(v*x)===1);
 const patterns=new Set();
 for(let a=1;a<q;a++)for(let c=1;c<q;c++)if(chi(m(-a*c))===-1)for(let h=0;h<q;h++){
   const C=Array.from({length:q},(_,y)=>1+chi(m((1-c*(y-h)**2)*inv(a))));
   if(C[0]!==0)continue;
   const o=C.flatMap((v,y)=>v===1?[y]:[]);
   if(o.length!==0&&(o.length!==2||chi(m(o[0]*o[1]))!==1))throw Error("wrong support");
   if(o.length)patterns.add(o.join(","));
 }
 if(patterns.size!==(q-1)*(q-3)/4)throw Error("missing pairs");
 console.log(q,patterns.size);
}
```

Math argument and finite regression only; not a Lean certificate, OpenGoat submission, or cover-size result.
