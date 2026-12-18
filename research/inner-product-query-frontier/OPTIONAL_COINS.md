# Optional independent XOR queries at heterogeneous costs

Suppose a fixed first-stage transcript leaves a binary target Y with posterior bias magnitude M. The final target is Y XOR a family of fresh independent coins; reading coin i costs c_i≥0 and its unobserved bias magnitude is β_i in [0,1]. We optimize payoff = probability correct minus query cost, conditional on the first-stage transcript. This solves the **second stage only**, not the problem of choosing that transcript's policy.

For a subset S of queried coins the payoff is
`(1 + M product_{i not in S} β_i)/2 − sum_{i in S} c_i.`
There is no advantage to letting the queried coin outcomes steer further coin choices at this stage. They can flip the sign of the XOR bias but cannot affect its magnitude or the law of the remaining independent coins. Backwards induction over unqueried sets therefore permits a deterministic plan.

## Exact rational algorithm

First assume M>0 and all 0<β_i<1. Set F=(M/2) times the product of the unqueried biases at an optimal S. Removing any queried coin i from S loses F(1−β_i) in accuracy, so optimality implies c_i≤F(1−β_i). Adding any unqueried j gains F(1/β_j−1), so c_j≥F(1/β_j−1). Consequently sorting by **c_i/(1−β_i)** places every queried item before every unqueried one: their ratios are at most F and strictly more than F respectively. Sorting by **c_i β_i/(1−β_i)** also works, with strictness on the queried side. Either order is rational and avoids logarithms. Evaluate every prefix, including the empty prefix, by suffix products and cumulative costs. Complexity is O(r log r) exact rational comparisons plus linear arithmetic, with usual polynomial bit overhead for explicit binary rational inputs.

If M=0, no query helps. β=1 coins never help; ignore them (zero-cost choices tie). If any β=0 coins are left unqueried, accuracy stays 1/2, so the cheapest choice in that family is no query. In the other family, buy all β=0 coins, charge their total cost, then use the positive-bias algorithm. Compare those two families.

If costs and biases are identical, the payoff is discrete convex in the queried count, so buy none or all. When β and c are common, the all-query choice is better exactly when M(1−β^r)/2>rc. This yields a simple causal threshold to reuse when the first stage controls M. For one coin with rarer-side mass a, the gain from the routing threshold instead of choosing always/never in advance is the Jensen gap `E[(aM−λ)_+] − (aE[M]−λ)_+`, strictly positive precisely when the two sides of the threshold each occur with positive probability. See the [minimal concrete example](CROSS_BLOCK_ADAPTIVITY.md) and its [Lean arithmetic check](CrossBlockArithmetic.lean).

## Finite exact-numeric regression

The bias and cost grids below are dyadic; comparison of ranking scores uses integer cross-products. Both orders matched exhaustive subsets on 3,500 separate fixtures each.

```javascript
let seed=80477; const rn=n=>Math.floor((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32*n);
for(let f=0;f<3500;f++){
 const n=1+rn(10), M=rn(17)/16, B=Array.from({length:n},()=>rn(7)+1),
       C=Array.from({length:n},()=>rn(17));
 const payoff=S=>{let q=0,r=1;for(let j=0;j<n;j++)if(S.has(j))q+=C[j]/64;else r*=B[j]/8;return M*r/2-q;};
 let best=-Infinity;
 for(let x=0;x<2**n;x++)best=Math.max(best,payoff(new Set(B.flatMap((_,j)=>x>>j&1?[j]:[]))));
 for(const power of [0,1]){
  const order=Array.from({length:n},(_,j)=>j)
   .sort((j,k)=>C[j]*(power?B[j]:1)*(8-B[k])-C[k]*(power?B[k]:1)*(8-B[j]));
  let got=-Infinity;
  for(let k=0;k<=n;k++)got=Math.max(got,payoff(new Set(order.slice(0,k))));
  if(got!==best)throw Error("prefix mismatch");
 }
}
```

The general policy result is analytic, not Lean-certified or submitted to OpenGoat.
