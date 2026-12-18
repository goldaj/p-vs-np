// Usage: node full-row.mjs
import assert from "node:assert/strict";
const mod=x=>(x+50)%5, pts=Array.from({length:25},(_,i)=>[i%5,(i/5)|0]);
const anc=pts.flatMap(([x,y],i)=>mod(x*x-2*y*y-1)===0?[i]:[]);
const mask=a=>a.reduce((b,i)=>b|(1<<i),0);
const pc=n=>{let k=0;for(;n;n&=n-1)k++;return k;};
const T=new Map();
for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++){
 const det=mod(a*d-b*c);if(!det)continue;
 for(let x=0;x<5;x++)for(let y=0;y<5;y++){
  const A=mask(anc.map(i=>{let [p,q]=pts[i];return mod(a*p+b*q+x)+5*mod(c*p+d*q+y);}));
  const q=(det===1||det===4)?1:0;
  if(T.has(A))assert.equal(T.get(A),q);T.set(A,q);
 }
}
assert.equal(T.size,1000);
const lines=[];
for(let a=-1;a<5;a++)for(let b=0;b<5;b++)lines.push(mask(pts.flatMap(([x,y],i)=>(a<0?x===b:y===mod(a*x+b))?[i]:[])));
const ext=A=>lines.reduce((z,L,i)=>!(L&A)?z|(1<<i):z,0);
const A=[...T.keys()], B=A.map(ext), g=A.map(()=>new Set()), H=[], count=new Map(), hloc={};
const row=Array.from({length:25},(_,p)=>A.flatMap((t,i)=>t&(1<<p)?[i]:[]));
for(let p=0;p<25;p++){
 const R=row[p];assert.equal(R.length,240);
 for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++){
  const a=R[i],b=R[j],ab=B[a]|B[b];
  assert.ok(pc(ab)<=17);
  if(p&&pc(ab)!==17)continue;
  for(let k=j+1;k<R.length;k++){
   const c=R[k],m=pc(ab|B[c]);if(!p)hloc[m]=(hloc[m]??0)+1;
   if(m!==24)continue;
   assert.equal(pc(ab),17);
   assert.equal(pc(B[a]&B[c]),1);assert.equal(pc(B[b]&B[c]),1);
   assert.equal(pc(B[a]&B[b]&B[c]),0);assert.equal(pc(A[a]&A[b]&A[c]),1);
   assert.equal(T.get(A[a]),T.get(A[b]));assert.equal(T.get(A[a]),T.get(A[c]));
   H.push([a,b,c,p]);
   for(const [v,w] of [[a,b],[a,c],[b,c]]){
    g[v].add(w);g[w].add(v);
    const id=Math.min(v,w)*1000+Math.max(v,w);count.set(id,(count.get(id)??0)+1);
   }
  }
 }
}
assert.equal(H.length,4000);assert.equal(count.size,12000);assert.ok([...count.values()].every(x=>x===1));
const components=[],seen=new Set();for(let i=0;i<A.length;i++)if(!seen.has(i)){
 const q=[i];seen.add(i);for(let n=0;n<q.length;n++)for(const j of g[q[n]])if(!seen.has(j)){seen.add(j);q.push(j);}
 components.push(q.length);}
assert.deepEqual(components,[500,500]);
for(let a=0;a<A.length;a++)for(const b of g[a])if(b>a){const C=[...g[a]].filter(c=>g[b].has(c));
 assert.equal(C.length,2);assert.ok(!g[C[0]].has(C[1]));}
const V=[...g[0]],vseen=new Set(),cycles=[];
for(const i of V)if(!vseen.has(i)){
 const q=[i];vseen.add(i);for(let n=0;n<q.length;n++){
  const nbr=V.filter(j=>g[q[n]].has(j));assert.equal(nbr.length,2);
  for(const j of nbr)if(!vseen.has(j)){vseen.add(j);q.push(j);}
 }cycles.push(q.length);
}
console.log(JSON.stringify({ellipses:A.length,hloc,fullRowTriples:H.length,edges:count.size,components,cycles},null,2));
