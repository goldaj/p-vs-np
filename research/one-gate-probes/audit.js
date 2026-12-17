// Exact upper coverage and lower witnesses for the n=5 one-gate completion game.
// Run with node audit.js. Every row is an integer bit mask on the five inputs.
const F=[x=>0,x=>1];
for(let i=0;i<5;i++){
 F.push(x=>(x>>i)&1,x=>1-((x>>i)&1));
 for(let j=i+1;j<5;j++)F.push(x=>((x>>i)&1)&((x>>j)&1),x=>((x>>i)&1)|((x>>j)&1));
}
function pc(x){let n=0;while(x){x&=x-1;n++;}return n;}
const J=Array.from({length:32},(_,i)=>i), M=J.map(x=>F.reduce((a,f,i)=>a|(f(x)<<i),0));
const T=J.map(i=>M.reduce((a,r,j)=>a|(((r>>>i)&1)<<j),0));
const assert=(x,msg)=>{if(!x)throw Error(msg);};
assert(F.length===32&&new Set(T).size===32,'candidate truth tables');
const mask=L=>L.reduce((s,j)=>s|(1<<j),0);
function reps(S){
 let v=0;const have=new Set();
 for(let i=0;i<32;i++){const a=T[i]&S;if(!have.has(a)){have.add(a);v|=1<<i;}}
 return v;
}
function win(L,S,q,K){
 const mem=new Map();
 function f(v,q){
  if(pc(v)<=K+q)return true; // eliminate at least one distinct pattern per informative probe
  if(q===0)return false;
  const key=(v>>>0)*16+q;
  if(mem.has(key))return mem.get(key);
  const A=[];
  for(const j of L){const x=v&M[j],y=v&~M[j];if(x&&y)A.push([x,y,Math.max(pc(x),pc(y))]);}
  A.sort((a,b)=>a[2]-b[2]);
  const ok=A.some(([x,y])=>f(x,q-1)&&f(y,q-1));
  mem.set(key,ok);return ok;
 }
 return f(reps(S),q);
}
function certificate(q,K){
 // Complete bit mask by which a prefix of q-1 rows ceases to be bad.
 const X=new Int32Array(1<<(5*(q-1)));
 const key=L=>L.reduce((s,j,i)=>s|(j<<(5*i)),0);
 let good=0;
 function build(L,start){
  if(L.length===q){let A=[-1];for(const k of L)A=A.flatMap(x=>[x&M[k],x&~M[k]]);
   if(A.every(x=>pc(x)<=K)){good++;X[key(L.slice(0,-1))]|=1<<L.at(-1);}return;
  }
  for(let j=start;j<32;j++)build([...L,j],j+1);
 }
 build([],0);
 let n=0,maxSize=0;
 function visit(L,S,start,blocked){
  n++;maxSize=Math.max(maxSize,L.length);
  assert(win(L,S,q,K),'upper-bound counterexample: '+L.join(','));
  for(let j=start;j<32;j++)if(!((blocked>>>j)&1)){
   let B=blocked;
   // For each new prefix of length q-1 ending at j, block its good completions.
   if(q>=2){
    function newPrefixes(P,k){if(P.length===q-2){B|=X[key([...P,j])];return;}
     for(let i=k;i<L.length;i++)newPrefixes([...P,L[i]],i+1);
    }
    newPrefixes([],0);
   }
   visit([...L,j],S|(1<<j),j+1,B);
  }
 }
 visit([],0,0,q===1?X[0]:0);
 return {q,K,goodFixedQuerySets:good,masksWithoutOne:n,maxSizeWithoutOne:maxSize};
}
const outer=J.filter(x=>pc(x)===1||pc(x)===4), mid=J.filter(x=>pc(x)===2);
function exact(L){
 const S=mask(L);
 assert(new Set(T.map(x=>x&S)).size===32&&new Set(T.map(x=>x&~S)).size===32,'two projection injections');
 return Array.from({length:11},(_,q)=>{
  for(let k=1;k<=32;k++)if(win(L,S,q,k))return k;
  throw Error('value missing');
 });
}
const O=exact(outer), W=exact(mid), P=[22,15,11,7].map((k,i)=>certificate(i+1,k));
const expected=[32,22,15,11,7,6,5,4,3,2,1];
assert(expected.every((x,i)=>x===Math.max(O[i],W[i])),'wrong exact frontier witness');
console.log(JSON.stringify({n:5,outer:O,weightTwo:W,certificates:P,exactWorstCase:expected},null,2));
