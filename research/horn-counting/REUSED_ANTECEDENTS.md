# Exact Horn counting with few reused antecedents

**Theorem.** For definite Horn rules with at most one rule per head, let k be the number of variables used in the bodies of at least two rules after deleting tautologies and duplicate literals. If L is the number of variables plus rule occurrences (including heads), the number of models is computable with O(2^k L) integer operations, with polynomial bit overhead per operation. The same algorithm works modulo any positive integer. No restriction on body width, cycle length or number of cycles is needed.

1. Enumerate assignments to the k designated variables. A rule with a fixed-false premise or fixed-true head is discharged. Erase every fixed-true premise. A surviving rule with fixed-false head forbids its entire remaining body from being true; replace its head with a private dummy guard fixed to 0. An empty such guard contributes zero.
2. Draw an edge from each remaining body variable to its rule's head or dummy guard. Each unfixed variable has at most one outgoing edge. Each weak component therefore ends at a sink or has one directed cycle, with in-trees attached. Dummies do not introduce multiplicity because their only allowed value is 0.
3. For each in-tree vertex, let T be the product of the child total counts, and U the product of child-true counts. An ordinary defined head has (false,true) counts (T−U,T); an unused free variable has (1,1); a dummy guard has (T−U,0). Empty products are 1, so a rule with no premises correctly forces its head true. Multiply component counts.
4. For a cycle vertex, conditional on cycle predecessor p, the number of assignments for current bit x is T if x=1 and T−pU if x=0, using its non-cycle children only. Thus in predecessor/current order 0,1 its transfer matrix is [[T,T],[T−U,T]]. Take the trace of the product around the cycle; it sums exactly the consistent cycle assignments.
5. Sum over branches. Each full model belongs to exactly one branch. No division is used, so the recurrence works over the integers and all residue rings. Tree elimination, cycle walk, and simplification are linear per branch. No intermediate exact count requires more than O(L) bits.

This extends the [forest/cycle boundary](README.md) to a concrete fixed-parameter algorithm. The reduction from independent sets there produces many reused inputs, so its general hardness is not contradicted. Here k counts repeated body *variables*, not repeated occurrences; four uses of the same extra variable cost only one bit of conditioning. Empty formulas and isolated variables are included. This is an analytic proof and finite regression, not a result certified by Lean or submitted to OpenGoat.

## Reproduce the finite check

Paste into a modern JavaScript runtime. Expected output: `2729`, consisting of all 729 choices of at most one body per head on three variables before discarding tautologies, and 2,000 deterministic samples on 4–10 variables. This checker uses exact Number arithmetic on those fixture sizes only; general production counts need integers of arbitrary precision.

```javascript
const count=(n, input) => {
  const rules=input.map(([h,b])=>[h,[...new Set(b)]]).filter(([h,b])=>!b.includes(h)),
    uses=Array(n).fill(0);
  for(const [,b] of rules) for(const v of b) uses[v]++;
  const high=uses.flatMap((u,i)=>u>1?[i]:[]);
  let result=0;
  for(let f=0;f<2**high.length;f++){
    const fixed=new Map(high.map((v,i)=>[v,(f>>i)&1]));
    const out=Array(n).fill(-1),degree=Array(n).fill(0),T=Array(n).fill(1),U=Array(n).fill(1),
      type=Array(n).fill(0);
    for(const v of high) type[v]=-1;
    let impossible=false;
    for(const [h,b] of rules){
      if(fixed.get(h)===1||b.some(v=>fixed.get(v)===0))continue;
      const body=b.filter(v=>!fixed.has(v));
      let w=h;
      if(fixed.has(h)){
        if(!body.length){impossible=true;break;}
        w=type.length;type.push(2);out.push(-1);degree.push(0);T.push(1);U.push(1);
      }else type[w]=1;
      degree[w]=body.length;
      for(const v of body){if(out[v]!==-1)throw Error('multiple parents');out[v]=w;}
    }
    if(impossible)continue;
    const queue=type.flatMap((e,v)=>e>=0&&degree[v]===0?[v]:[]);let prod=1;
    for(let i=0;i<queue.length;i++){
      const v=queue[i],a=type[v]===0?T[v]:T[v]-U[v],b=type[v]===2?0:T[v],p=out[v];
      if(p<0)prod*=a+b;
      else{T[p]*=a+b;U[p]*=b;if(--degree[p]===0)queue.push(p);}
    }
    for(let v=0;v<type.length;v++){
      if(!degree[v])continue;
      let w=v,A=1,B=0,C=0,D=1;
      do{
        degree[w]=0;
        const t=T[w],u=U[w];
        [A,B,C,D]=[(A+B)*t-B*u,(A+B)*t,(C+D)*t-D*u,(C+D)*t];
        w=out[w];
      }while(w!==v);
      prod*=A+D;
    }
    result+=prod;
  }
  return result;
};
let cases=0;
function check(n,r){
 const exact=Array.from({length:2**n},(_,m)=>
   r.every(([h,b])=>((m>>h)&1)||b.some(v=>!((m>>v)&1)))).filter(Boolean).length;
 if(exact!==count(n,r))throw Error(JSON.stringify({n,r,exact,got:count(n,r)}));
 cases++;
}
for(let i=0;i<9**3;i++){
 let x=i,r=[];
 for(let h=0;h<3;h++){
   let b=x%9;x=Math.floor(x/9);
   if(b<8)r.push([h,[0,1,2].filter(v=>(b>>v)&1)]);
 }
 check(3,r);
}
let seed=173359407;
function rng(n){
 seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 return Math.floor(seed/2**32*n);
}
for(let i=0;i<2000;i++){
 const n=4+rng(7),r=[];
 for(let h=0;h<n;h++)if(rng(4)!==0)
   r.push([h,Array.from({length:n},(_,v)=>v).filter(v=>v!==h&&rng(3)===0)]);
 check(n,r);
}
console.log(cases);
```
