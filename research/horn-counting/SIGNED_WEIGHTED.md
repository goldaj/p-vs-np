# Signed weighted CNF: optimal orientation and exact recurrence

This extends the [definite-Horn result](REUSED_ANTECEDENTS.md). Deduplicate literals and discard tautological clauses first. Distinct listed variables, including unused ones, are counted. A clause may distinguish one of its literals as its head, and no variable may be distinguished twice; a clause without a head is called a guard. A variable is reused if it has at least two nondistinguished occurrences. Define k as the least possible number of reused variables.

Let R count variables with occurrence degree at least 3. Form a multigraph with clauses as vertices and a separate edge for each degree-two variable joining its two clauses. Then
`k = R + sum over components max(0, edges − vertices).`
Indeed degree at least 3 necessarily contributes; degree ≤1 never does. A degree-two variable avoids contributing exactly when its edge receives an endpoint not already assigned. In a tree assign edges to their children from an arbitrary root. In a connected component containing a cycle (including a parallel pair) orient one cycle cyclically, extend to a spanning unicyclic subgraph, and assign attached tree edges to their children. This assigns all vertices. Thus the maximum matched edges per component is min(edges,vertices), and a good designation can be constructed in linear graph-processing time. The verifier below instead uses ordinary augmenting paths for an independent implementation.

**Counting.** Assign the k reused variables before branching on any others. Simplify clauses by removing satisfied clauses and false literals. Each remaining variable feeds at most one head or guard, each guarded by one clause; represent headless residual clauses by private dummy sinks fixed to 0 with unit counting weight. If a surviving clause is empty its branch is zero. Every weak component of this directed variable-to-head/guard graph has one sink or one directed cycle. In a tree message let T be the product of child total weights and U the product of the child weights at their **falsifying** literal values. The conditional count at the head is its own literal weight times T, except at the value falsifying its head literal, where the factor is T−U. For a dummy, simply use T−U. For a cycle transfer apply the subtraction only if both the preceding cycle variable and the head falsify their own literals in the same clause, and take the trace of the 2×2 product. Multiply all components and the weights of fixed variables, then sum branches. This uses O(2^k L) ring operations after orientation, for L the variable and clause occurrence size. No divisions, so residues and zero or signed weights are allowed. The polynomial bit overhead for ordinary bounded-bit integer input weights follows by summing or multiplying a bounded number of factors per monomial.

The regression compared weighted counts against full enumeration for 2,300 normalized deterministic CNFs (1–9 variables, 0–9 clauses, integer weights 0–3); 831 had k>0. An independent 6,000-case multigraph test also checked the optimal matching value formula. This is parameterized tractability, not a polynomial algorithm for unrestricted CNF, a Lean theorem, or an OpenGoat submission.

## Reproduce the weighted-count check

```javascript
const count=(n, clauses, weights)=>{
 const occ=Array.from({length:n},()=>[]);
 for(let i=0;i<clauses.length;i++)for(const [v] of clauses[i])occ[v].push(i);
 const heads=Array(clauses.length).fill(-1);
 function match(v,seen){
  for(const c of occ[v])if(!seen.has(c)){
   seen.add(c);
   if(heads[c]===-1||match(heads[c],seen)){heads[c]=v;return true;}
  }
  return false;
 }
 for(let v=0;v<n;v++)if(occ[v].length===2)match(v,new Set());
 const defined=new Set(heads);
 const high=occ.flatMap((cs,v)=>cs.length>=3||cs.length===2&&!defined.has(v)?[v]:[]);
 let result=0;
 for(let f=0;f<2**high.length;f++){
  const fixed=new Map(high.map((v,i)=>[v,(f>>i)&1]));
  const out=Array(n).fill(-1),bad=Array(n).fill(-1),deg=Array(n).fill(0);
  const ownBad=Array(n).fill(-1),T=Array(n).fill(1),U=Array(n).fill(1),w=weights.slice();
  let okay=true,p=high.reduce((x,v)=>x*weights[v][fixed.get(v)],1);
  for(let ci=0;ci<clauses.length;ci++){
   const L=clauses[ci];if(L.some(([v,b])=>fixed.get(v)===b))continue;
   const body=L.filter(([v])=>!fixed.has(v)), h=heads[ci], j=body.findIndex(([v])=>v===h);
   if(!body.length){okay=false;break;}
   let node=h;
   if(j===-1){
    node=w.length;w.push([1,0]);out.push(-1);bad.push(-1);deg.push(0);ownBad.push(0);T.push(1);U.push(1);
   }else ownBad[h]=1-body.splice(j,1)[0][1];
   deg[node]=body.length;
   for(const [v,b] of body){if(out[v]!==-1)throw Error('multiple parents');out[v]=node;bad[v]=1-b;}
  }
  if(!okay)continue;
  const queue=w.flatMap((_,v)=>!fixed.has(v)&&deg[v]===0?[v]:[]);
  for(let i=0;i<queue.length;i++){
   const v=queue[i], dst=out[v], z=w[v].map((x,b)=>x*(T[v]-(ownBad[v]===b?U[v]:0)));
   if(dst<0)p*=z[0]+z[1];
   else{T[dst]*=z[0]+z[1];U[dst]*=z[bad[v]];if(--deg[dst]===0)queue.push(dst);}
  }
  const done=new Set();
  for(let v=0;v<w.length;v++)if(deg[v]&&!done.has(v)){
   let pred=v,node=out[v],M=[1,0,0,1];
   do {
    const A=Array.from({length:4},(_,j)=>w[node][j%2]*(T[node]-((j>>1)===bad[pred]&&j%2===ownBad[node]?U[node]:0)));
    M=[M[0]*A[0]+M[1]*A[2],M[0]*A[1]+M[1]*A[3],M[2]*A[0]+M[3]*A[2],M[2]*A[1]+M[3]*A[3]];
    done.add(node);pred=node;node=out[node];
   }while(pred!==v);
   p*=M[0]+M[3];
  }
  result+=p;
 }
 return [result,high.length];
};
let seed=9799323;
const rn=n=>(seed=(1664525*seed+1013904223)>>>0)>>>8 ? Math.floor((seed>>>8)*n/16777216):0;
let nonzeroK=0;
for(let i=0;i<2300;i++){
 const n=1+rn(9),m=rn(10);
 const cls=Array.from({length:m},()=>Array.from({length:n},(_,v)=>v).filter(()=>rn(4)===0).map(v=>[v,rn(2)]));
 const W=Array.from({length:n},()=>[rn(4),rn(4)]);
 let brute=0;
 for(let x=0;x<2**n;x++)if(cls.every(c=>c.some(([v,b])=>(x>>v&1)===b)))brute+=W.reduce((a,w,v)=>a*w[x>>v&1],1);
 const [got,k]=count(n,cls,W);
 if(got!==brute)throw Error("weighted mismatch");
 nonzeroK+=k>0;
}
if(nonzeroK!==831)throw Error("changed fixture");
```
