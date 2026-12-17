// F4, two Cartesian axes: independent verification from A^T diag(u) A.
const F=[0,1,2,3], bits=[[0,0],[0,1],[1,0],[1,1]];
const mul=(a,b)=>{let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7;}return r;};
const sum=xs=>xs.reduce((s,x)=>s^x,0);
const dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i])));
const pairs=F.flatMap((u,i)=>F.slice(i+1).map(v=>[u,v]));
const us=F.flatMap(a=>F.flatMap(b=>F.flatMap(c=>F.map(d=>[a,b,c,d]))));
const masks=Array.from({length:16},(_,i)=>F.map(k=>(i>>k)&1));
function evalW(x,b){return mul(b[0]?x[0]:1^x[0],b[1]?x[1]:1^x[1]);}
let tests=0,good=0;
for(const a of pairs)for(const b of pairs){
 const X=a.flatMap(x=>b.map(y=>[x,y]));
 const M=bits.map(u=>X.map(x=>evalW(x,u)));
 const v=[];
 for(const u of us){
  const Q=M.map(r=>M.map(s=>sum(F.map(i=>mul(u[i],mul(r[i],s[i]))))));
  if(Q.every((r,j)=>r.every((x,k)=>j===k||!x)))v.push(F.map(i=>Q[i][i]));
 }
 const L=masks.filter(z=>v.every(w=>!dot(z,w)));
 for(const x of F)for(const y of F){
  const w=bits.map(b=>evalW([x,y],b));
  const result=L.every(z=>!dot(z,w));
  const rule=[a,b].every((r,i)=>{
   const k=r.filter(z=>z<2);
   return k.length===2||(k.length===1&&k[0]===[x,y][i]);
  });
  if(result!==rule)throw Error('Cartesian F4 mismatch');
  tests++;good+=+result;
 }
}
console.log(JSON.stringify({tests,good}));
