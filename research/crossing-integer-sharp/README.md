# Sharp constant in the integer-sampling crossing step

The [OpenGoat lemma](https://opengoat.com/c/pnp/t/e27655ea0651) proves a factor 256. With **the same hypothesis** the optimal factor is 343/4. This note treats the abstract integer optimization only; it is not a new Lean verdict or a claim that the geometric crossing bound is sharp.

Assume n>0, m≥4n, and q²m≤3q³n+cr for all positive integers q. Put x=m/n and L_q(x)=q²(x−3q), hence cr/n≥L_q(x). Adjacent lines L_q and L_(q+1) meet at R_q=3(3q²+3q+1)/(2q+1)=(9/4)(2q+1)+3/[4(2q+1)]. For q≥1 these endpoints increase without bound, R_1=7, and the intervals [4,R_1], [R_1,R_2], … assign integer sample choices q=1,2,… .

At R_q, writing z=q(q+1)≥2,
`R_q³/L_q(R_q) = 9(3z+1)³/[(4z+1)z²] ≤ 343/4`.
Indeed the cleared difference equals `(z−2)(400z²+171z+18)`. Both adjacent lines agree there. At x=4 the q=1 ratio is 64. By convexity of x³, on each interval it stays below the chord through its endpoint values; each endpoint is at most (343/4)L_q. Since L_q is affine, x³≤(343/4)L_q(x) across the interval. Therefore 4m³≤343n²cr.

For equality take m=7n and cr=4n. Both q=1 and q=2 give L_q(7)=4; q≥3 gives a negative value, so the abstract premise is satisfied and no smaller uniform constant is possible. There is no need to realize this triplet by a drawing to establish sharpness for the stated premise.

Finite corroboration, not part of proof: all 124,864 integer pairs 1≤n≤64 and 4n≤m≤64n, compute `cr_min=max_{q≥1} q²(m−3qn)` over the positive values and test `4*m**3 <= 343*n**2*cr_min`. All pass; the 64 equalities are exactly m=7n.
