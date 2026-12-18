# Exact depth extremum for deterministic fixed queries on a Hamming slice

Let d≥4 and N=2^d. Put a distinct input coordinate at each internal node of a complete binary tree of depth d, and leave one spare input coordinate. Follow the selected branch until the bottom query, whose bit is the answer. On every weight-W slice with d≤W≤N−d, the deterministic adaptive cost is exactly **d** and the fixed (nonadaptive) cost is exactly **2^d−1**. In particular 32 bits of weight 16 give 5 versus 31; this is a different example from [20 bits and 5 versus 19](README.md).

No depth-d binary decision tree can use more than 2^d−1 distinct coordinates, so reading all of its coordinates is a universal fixed-query upper bound. The assertion specific to the slice is that all pairs of coordinates are distinguished by a weight-preserving swap on the stated slices. A shallower binary tree would use too few coordinates to match this fixed-query lower bound.

## Exact fixed cost on thinner slices

For 1≤W≤N−1 set w=min(W,N−W). The exact fixed cost is
`2 Σ_{j=0}^{w−1} binom(d−1,j) − 1`
(out-of-range coefficients are zero). The all-zero and all-one slices have cost zero. Complementing the input and mirroring tree positions exchanges the slices W and N−W and complements the result, so consider W≤N/2.

At a node v let p(v) be the number of right turns on its path. Say v is active if p(v)+1≤W for a bottom node or p(v)+2≤W otherwise; the spare is inactive. An inactive bit can be flipped without changing the function whenever both assignments have weight ≤W. For an inactive bottom node, reaching it with bit 1 requires too many ones. At an inactive earlier node, either bit 1 is infeasible on its route or the prefix and that bit consume the full weight budget, so neither version has anything left for a terminal 1. Bits off the actual route do not matter. Swap two inactive bits by removing the existing 1 before inserting it elsewhere, remaining inside the ball on both moves.

For a swap between an active u and v not its ancestor (if both are active choose the shallower as u), fix the route to u. If u is a terminal query, prescribe opposite bits at u and v and the answer flips. Otherwise choose the original branch bit a at u so the original route enters a subtree avoiding v, and prescribe v=1−a. The two suffixes after the swap lie in disjoint subtrees. Set unspecified suffix branch bits to zero; account for v if visited on the swapped route. If v is the new terminal bit its value is already fixed and the old terminal can be assigned the opposite value. Otherwise prescribe new terminal 0 and old terminal 1. In the original string there are at most p(u)+2 ones (p(u)+1 in the bottom case) and at most 2d prescribed bits. Hence weight W can be reached by filling unspecified positions, because N−W≥N/2≥2d. If instead v is an inactive ancestor of active u, then u must be a bottom node, p(v)=W−1, and proceeding toward u takes the 0 branch at v. Prescribe bit 1 at u; after the swap the route takes the other branch at v, where the terminal bit can be fixed to zero. This also fits the same weight and prescribed-bit budget.

Thus active coordinates are singleton swap-invariance classes, and the inactive coordinates are one class. The [fixed-query class criterion](README.md) says the optimal number of reads is N minus the largest class size, hence the number of active coordinates. The bottom nodes contribute Σ_{j=0}^{W−1} binom(d−1,j), and the earlier nodes contribute Σ_{j=1}^{W−1} binom(d−1,j) by summing across depths. At W≥d the only inactive coordinate is the spare. The thin-slice formula does not assert an adaptive optimum there.

## Independent finite witness check

For each pair u,v, enumerate possible terminal nodes for the original and swapped input and force opposite outputs. Pull both path constraints back to original coordinates. Consistent partial prescriptions extend to the slice iff the fixed ones and zeros fit its two budgets. This is independent of the constructive proof and avoids scanning all balanced strings at d=5. The check finds all 496 changing pairs for d=5 at W=5,16,27, and respectively 31, 243, 441, 493 at W=1,2,3,4 (with fixed costs 1,9,21,29). d=4, W=4 gives all 120 pairs.

```javascript
const check = (d,W)=>{
 const N=2**d,start=2**(d-1)-1;
 const settings=(v,b)=>{let arr=[[v,b]];while(v>0){const u=Math.floor((v-1)/2);arr.push([u,v-(2*u+1)]);v=u;}return arr;};
 const leaves=Array.from({length:2**(d-1)},(_,i)=>i+start);
 let active=0,changed=0;
 const cost=Array.from({length:N},(_,u)=>u===N-1?Infinity:settings(u,0).slice(1).reduce((s,[x,v])=>s+v,0)+(u>=start?1:2));
 for(let u=0;u<N;u++)for(let v=u+1;v<N;v++){
  const trans=x=>x===u?v:x===v?u:x;
  let found=false;
  outer: for(const a of leaves)for(const b of leaves)for(let bit=0;bit<=1;bit++){
   let ones=0,zeros=0;const fix=(x,z)=>{let t=1<<x;if(z){if(zeros&t)return false;ones|=t;}else{if(ones&t)return false;zeros|=t;}return true;};
   if(!settings(a,bit).every(([x,z])=>fix(x,z)))continue;
   if(!settings(b,1-bit).every(([x,z])=>fix(trans(x),z)))continue;
   const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
   if(pc(ones)<=W&&pc(zeros)<=N-W){found=true;break outer;}
  }
  const expected=Math.min(cost[u],cost[v])<=Math.min(W,N-W);
  if(W<=N/2&&found!==expected)throw [d,W,u,v,found,expected];
  changed+=found;
 }
 return changed;
};
for (const [d,w,n] of [[4,4,120],[5,1,31],[5,2,243],[5,3,441],[5,4,493],[5,5,496],[5,16,496],[5,27,496]])
 if (check(d,w)!==n) throw Error("wrong witness count");
```

This is an analytic proof and finite check, not a Lean certificate, OpenGoat submission, or points claim. The ordinary complete-tree construction is elementary; the result here is the weight-slice analysis.
