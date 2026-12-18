// Usage: node pivotal.mjs
import assert from "node:assert/strict";
const cache=new Map();
const variable=i=>({op:"x",id:String(i),i});
function join(op,a,b){
  const child=[...(a.op===op?a.child:[a]),...(b.op===op?b.child:[b])].sort((a,b)=>a.id.localeCompare(b.id));
  return {op,child,id:op+"("+child.map(g=>g.id).join(",")+")"};
}
function trees(S){
  if(cache.has(S)) return cache.get(S);
  let u=new Map();
  if(!(S&(S-1))){let g=variable(31-Math.clz32(S));u.set(g.id,g);}
  else for(let A=(S-1)&S;A;A=(A-1)&S){
    const B=S^A;if(A>B)continue;
    for(const a of trees(A))for(const b of trees(B))for(const op of ["&","|"]){const g=join(op,a,b);u.set(g.id,g);}
  }
  const out=[...u.values()];cache.set(S,out);return out;
}
function evalAt(t,x){
  if(t.op==="x")return (x>>t.i)&1;
  return +(t.op==="&"?t.child.every(g=>evalAt(g,x)):t.child.some(g=>evalAt(g,x)));
}
function pathSiblings(t,j){
  if(t.op==="x")return t.i===j?[]:null;
  for(const g of t.child){const w=pathSiblings(g,j);if(w!==null)return [...w,...t.child.filter(h=>h!==g)];}
  return null;
}
function parity(x){let y=0;for(;x;x&=x-1)y^=1;return y;}
for(let n=1;n<=6;n++){
  const ts=trees((1<<n)-1);let fixed=0,both=0,sharp=0;
  for(const t of ts)for(let j=0;j<n;j++){
    const c=[0,0],B=1<<j,p=pathSiblings(t,j);
    for(let x=0;x<(1<<n);x++)if(!(x&B)&&evalAt(t,x)!==evalAt(t,x|B)) c[parity(x)]++;
    assert.ok(c[0]+c[1]>0);
    const lumps=p.filter(x=>x.op!=="x");
    assert.equal(c[0]*c[1]===0,lumps.length===0);
    assert.ok(Math.abs(c[0]-c[1])*lumps.reduce((k,s)=>k*((1<<s.child.length)-1),1)<=c[0]+c[1]);
    if(lumps.length){both++;if(3*Math.abs(c[0]-c[1])===c[0]+c[1])sharp++;} else fixed++;
  }
  console.log(JSON.stringify({n,trees:ts.length,fixed,both,sharp}));
}
