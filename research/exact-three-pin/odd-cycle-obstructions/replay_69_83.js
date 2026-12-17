"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function rep(n,d,units){for(const u of units){const a=d.map(x=>u*x%n).sort((a,b)=>a-b);for(let i=0;i<3;i++){if(a[i]<d[i])return false;if(a[i]>d[i])break}}return true}
function shortest(n,d){const Q=[0],prev=new Int16Array(n).fill(-1);prev[0]=0;for(let i=0;i<Q.length;i++)for(const hop of d){const w=(Q[i]+hop)%n;if(w===0){const c=[];let v=Q[i];while(v){c.push(v);v=prev[v]}c.push(0);c.reverse();return c;}if(prev[w]===-1){prev[w]=Q[i];Q.push(w);}}throw Error("cycle missing");}
function check(n,d,c){if(new Set(c).size!==c.length||c.some((a,i)=>!d.includes((c[(i+1)%c.length]-a+n)%n)))throw Error("bad certificate");}
function signature(n,a){const z=[...a].sort((a,b)=>a-b),g=[z[1]-z[0],z[2]-z[1],z[3]-z[2],n+z[0]-z[3]];let best=null;for(let k=0;k<4;k++){const x=[g[k],g[(k+1)%4],g[(k+2)%4],g[(k+3)%4]];let key=x.reduce((s,v)=>s*n+v,0);if(best===null||key<best[0])best=[key,[0,x[0],x[0]+x[1],x[0]+x[1]+x[2]]]}return best;}
function next(state){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0}
function walk(n,d,state){let seq=[],pos=new Int16Array(n).fill(-1),v=0;while(pos[v]<0){pos[v]=seq.length;seq.push(v);state=next(state);v=(v+d[state%3])%n;}return [seq.slice(pos[v]),state]}
function replay(n){
 const units=Array.from({length:n-1},(_,i)=>i+1).filter(u=>gcd(n,u)===1);
 let nrep=0,short=0,witnesses=0,maxwalk=0,remain=[];
 for(let a=1;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const d=[a,b,c];if(!rep(n,d,units))continue;nrep++;
  const s=shortest(n,d); check(n,d,s);
  if(s.length<4){short++;continue;}
  let C=new Map();
  for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let k=j+1;k<s.length;k++)for(let l=k+1;l<s.length;l++){const [key,x]=signature(n,[s[i],s[j],s[k],s[l]]);C.set(key,x);}
  let state=(0x9e3779b9 ^ n*1000009 ^ a*105889 ^ b*6803 ^ c*83)>>>0,w=0;
  while(C.size&&w<2000){
   let cyc;[cyc,state]=walk(n,d,state);check(n,d,cyc);w++;witnesses++;
   const set=new Set(cyc);
   for(const [key,x] of C) if(!cyc.some(v=>x.every(t=>set.has((v+t)%n)))) C.delete(key);
  }
  maxwalk=Math.max(maxwalk,w);
  if(C.size)remain.push({d,C:[...C.values()]});
 }
 return {n,nrep,short,witnesses,maxwalk,remain};
}
function fallback(result){
 const {n}=result;let solved=0,total=0,maxIter=0;
 for(const {d,C} of result.remain){
  if(d.join(",")!=="1,2,3")throw Error("unsupported survivor");
  let left=C.slice(),state=(12379823^n*397751)>>>0; total+=left.length;
  for(let iter=0;iter<20000&&left.length;iter++){
   const cyc=[];let v=0;
   const bias=[2,4,8,16,30][iter%5];
   while(v<n){cyc.push(v);state=next(state);let d=state%100<bias?1+(state>>>10)%2:3;d=Math.min(d,n-v);v+=d;}
   check(n,d,cyc);
   const set=new Set(cyc);
   for(let j=left.length-1;j>=0;j--)if(!cyc.some(v=>left[j].every(t=>set.has((v+t)%n)))){solved++;left.splice(j,1);}
   maxIter=iter+1;
  }
  if(left.length)throw Error(JSON.stringify({n,left}));
 }
 return {solved,total,maxIter};
}
for(const n of [69,71,73,75,77,79,81,83]){const r=replay(n);const p=fallback(r);console.log(JSON.stringify({n,nrep:r.nrep,short:r.short,witnesses:r.witnesses,...p}));}
