// Exhaust all 2x2 invertible matrices and targets over F4.
const elems=[0,1,2,3], xorsum=a=>a.reduce((s,x)=>s^x,0);
function mul(a,b){let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7;}return r;}
function inv(a){return elems.find(b=>mul(a,b)===1);}
function arrs(n){let a=[[]];for(let i=0;i<n;i++)a=a.flatMap(z=>elems.map(x=>[...z,x]));return a;}
const mats=arrs(4),vecs=arrs(2),bits=[[0,0],[0,1],[1,0],[1,1]];
const dot=(a,b)=>xorsum(a.map((x,i)=>mul(x,b[i])));
const qform=(r,H)=>xorsum(H.map((x,k)=>mul(mul(r[k>>1],x),r[k&1])));
function graphGenerators(A,U){
 const adj=Array.from({length:4},()=>[]),fixed=new Set();
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){
  const a=A[i][j],b=U[i][j];
  if(a&&b){adj[i].push([2+j,mul(a,inv(b))]);adj[2+j].push([i,mul(b,inv(a))]);}
  else if(a)fixed.add(i);else if(b)fixed.add(2+j);
 }
 const done=new Set(),C=[];
 for(let q=0;q<4;q++)if(!done.has(q)){
  const vals=new Map([[q,1]]),queue=[q];done.add(q);let ok=true;
  for(const z of queue){if(fixed.has(z))ok=false;for(const [w,r] of adj[z]){
   const val=mul(vals.get(z),r);
   if(vals.has(w)){if(vals.get(w)!==val)ok=false;}else{vals.set(w,val);queue.push(w);done.add(w);}
  }}
  if(ok)C.push([vals.get(2)??0,vals.get(3)??0]);
 }
 return C;
}
let checked=0,totalValid=0,allWeightReduction=0;
for(const [a,b,c,d] of mats){
 const det=mul(a,d)^mul(b,c);if(!det)continue;
 const A=[[a,b],[c,d]],U=[[d,c],[b,a]].map(r=>r.map(x=>mul(x,inv(det))));
 const L=new Set(mats.filter(H=>A.every(row=>!qform(row,H))).map(H=>H[0]+4*H[3]));
 const G=graphGenerators(A,U);
 for(const w of vecs){
  const valid=bits.every(z=>!L.has(z[0]+4*z[1])||!dot(w,z));
  const graph=bits.every(z=>G.some(v=>dot(v,z))||!dot(w,z));
  if(valid!==graph)throw Error('validity mismatch');
  if(w.every(Boolean)&&valid){if(![0,1].every(j=>G.some(v=>v[j])))throw Error('full weight mismatch');allWeightReduction++;}
  totalValid+=+valid;checked++;
 }
}
const A=[[1,0],[3,2]],U=[[1,2],[0,3]];
const G=graphGenerators(A,U);
if(JSON.stringify(G)!=='[[1,0]]')throw Error('binary-target example mismatch');
console.log(JSON.stringify({checked,totalValid,allWeightReduction,binaryTargetGenerators:G}));
