import assert from "node:assert/strict";
for(const [n,asz,bsz,expected] of [[17,35,140,7],[19,46,204,8],[23,70,385,9],[29,117,819,11]]){
 const M=(1<<n)-1,rot=x=>((x<<1)&M)|(x>>(n-1));
 const spins=x=>{const a=[];for(let i=0;i<n;i++,x=rot(x))a.push(x);return a;};
 const canonical=x=>{for(let w=rot(x);w!==x;w=rot(w))if(w<x)return false;return true};
 const comb=(l,w,visit)=>{let x=(1<<w)-1;const N=1<<l;while(x<N){visit(x);const u=x&-x,v=u+x;x=v+(((v^x)/u)>>2);}};
 const W=[];comb(n,4,w=>{if(canonical(w))W.push(spins(w));});
 const A=[];comb(n-1,3,w=>{w<<=1;
  for(let k=2;k<n;k++){let a=0,q=w;while(q){const z=q&-q;const i=31-Math.clz32(z);a|=1<<(i*k%n);q^=z;}if(a<w)return;}A.push(w);
 });
 assert.equal(A.length,asz);assert.equal(W.length,bsz);
 let max=0,cycles=0;
 for(const Z of A){
  let live=W.slice(),kill=0;const steps=[];for(let i=1;i<n;i++)if(Z>>i&1)steps.push(i);
  for(let L=2;L<=12&&live.length;L++){
   function walk(x,mask,len){for(const delta of steps)if(live.length){
    const y=(x+delta)%n;
    if(!y){if(len===L){cycles++;live=live.filter(o=>o.some(r=>(mask&r)===r));}}
    else if(len<L&&!(mask&(1<<y)))walk(y,mask|(1<<y),len+1);
   }}
   walk(0,1,1);if(!live.length){kill=L;max=Math.max(max,L);}
  }
  assert.equal(live.length,0); assert(kill>0);
 }
 assert.equal(max,expected);
 console.log({n,offsetSets:A.length,allOneOrbits:W.length,max,cycles});
}
