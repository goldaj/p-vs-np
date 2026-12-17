# Layout 66: the wrong-blue power tests do not force kernel invariance

**Scope:** this answers the W/D survey, not the complete three-target reader construction. It provides integer matrices satisfying the algebraic fit convention of [og-898b956f2423](https://opengoat.com/c/pnp/t/898b956f2423.json), not a realization by a signed graph. The concrete computation was checked separately.

Let e1,e2,e3 be the coordinate columns, q=e1+e2, r=e1 and W=diag(0,1,1). Use the same W and D on both readers:

    D = W+q r^T = [[1,0,0],[1,1,0],[0,0,1]],
    M = W+2q r^T = [[2,0,0],[2,1,0],[0,0,1]].

W has rank 2, det D=1, and D sends e1 spanning ker W to q, which is not in ker W. Use initial states x=e1 and y=e1-e2. Use the same two independent linear red forms e1^T, e3^T on both readers, so the score is x1*y1+x3*y3. The empty score is 1.

## Layout fit

In the parent parameterization choose base transition A(none,false)=M, with deletion factors u=q, v=r. The added rank-one term makes A(none,true)=M+q r^T. For blue r_c=p_c=1 on both readers, set the active (a0,b0,h0)=(-4q,r,1). The unkept blue is M-4q r^T and the kept one adds q(2r)^T, giving W. For green choose (a0,b0,h0)=(-q,r,1) on the left and (q,-r,1) on the right, with the specified slots (r_c,p_c)=(1,1) left and (1,0) right. Its deleted/false transition is M-q r^T=D on both readers. For red use (a0,b0)=(e2,e2), (a1,b1)=(e3,e3), h0=h1=1 on the left and no active modifier on the right, as the slots are (2,1) left and (0,0) right. These choose admissible fit factors for every slot; they intentionally impose no unasked requirement on the remaining scores or words.

## Vanishing, with or without mixed blocks

W x=0, hence both W and D W kill the left initial state. Since D y=e1, W D kills the right initial state. The respective powered score vanishes for every positive exponent, not merely through nine. There is also a stronger direct check on the subalphabet: both initial states have third coordinate zero and both matrices preserve that property. D preserves the first coordinate, while W sets it to zero. Consequently any word built only from W,D with any W has red score zero. Using D alone gives score 1. This is quotient behaviour, not invariance of the W kernel under D.

The exact [JavaScript replay](audit.js) verifies the fit identities, all 27 requested powers and 54 words of lengths up to 9 with at most one D. Layout notation treats kept as true and deleted as false, as in the parent formal parameterization. No all-colour fit or Lean certificate is claimed.
