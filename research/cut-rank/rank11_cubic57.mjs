import assert from "node:assert/strict";
const pop=n=>{let s=0;while(n){n&=n-1;s++;}return s;};
function comb(a,k,cb,t=0,q=[]){if(q.length===k)return cb(q);for(let i=t;i<=a.length-(k-q.length);i++)comb(a,k,cb,i+1,[...q,a[i]]);}
function perm(a,cb,b=[]){if(!a.length)return cb(b);for(let i=0;i<a.length;i++)perm(a.filter((_,k)=>k!==i),cb,[...b,a[i]]);}
const totals=[];
for(let p=5;p<=9;p++){
 const q=11-p,h=p-5,m=24-2*p,qmask=(1<<q)-1;
 const P=Array.from({length:q},(_,i)=>i), pp=[];comb(P,2,x=>pp.push(x));
 const triples=Array.from({length:2048},(_,x)=>x).filter(x=>pop(x)===3&&pop(x&qmask)<=3*q-m);
 const profiles=new Map();
 function heavy(t,ts,qn){
  if(ts.length===h){
   let best=null, key=null;
   perm(ts,ts=>{
    const f=i=>ts.reduce((x,t,j)=>x|(((t>>i)&1)<<j),0);
    const v=[...P.map(f).sort((a,b)=>a-b),...Array.from({length:p},(_,i)=>f(i+q)).sort((a,b)=>a-b)], k=v.join(",");
    if(key===null||k<key){key=k;best=v;}
   });
   profiles.set(key,best);return;
  }
  for(let i=t;i<triples.length;i++){
   const k=triples[i], r=qn+pop(k&qmask);
   if(r>3*q-m||ts.some(u=>pop(u&k)>1))continue;
   heavy(i+1,[...ts,k],r);
  }
 }
 heavy(0,[],0);
 let bareCount=0,config=0,rank=0,max=0;
 for(const t of profiles.values()){
  const z=3*q-m-t.slice(0,q).reduce((a,b)=>a+pop(b),0);
  comb(pp,z,bare=>{
   if(bare.some(([i,j])=>t[i]&t[j]))return;
   const caps=t.slice(0,q).map(x=>3-pop(x));
   for(const [i,j] of bare){caps[i]--;caps[j]--;}
   if(caps.some(x=>x<0))return;bareCount++;
   function rec(i,opts,previous){
    if(i===11){
     assert(caps.every(x=>x===0));config++;
     const M=Array(11).fill(0);
     for(let j=q;j<11;j++)M[j]|=1<<(j-q);
     for(let j=0;j<11;j++)for(let k=0;k<h;k++)if(t[j]>>k&1)M[j]|=1<<(p+k);
     let k=p+h;
     for(const [a,b] of bare){M[a]|=1<<k;M[b]|=1<<k;k++;}
     for(let j=q;j<11;j++)for(const a of opts[j-q]){M[j]|=1<<k;M[a]|=1<<k;k++;}
     assert.equal(k,19);
     const v=new Uint32Array(2048);
     for(let s=1;s<2048;s++){const low=s&-s;v[s]=v[s^low]^M[31-Math.clz32(low)];if(!v[s])return;}
     rank++;
     let hits=0;
     for(let s=1;s<2048;s++){const y=v[s];if((s&(s-1))!==0&&pop(y)===3&&M.every(r=>pop(r&y)<=1))hits++;}
     max=Math.max(max,hits);
     return;
    }
    const rem=2-pop(t[i]), list=rem===2?pp:rem===1?P.map(j=>[j]):[[]];
    const start=i===q||t[i]!==t[i-1]?0:previous;
    for(let k=start;k<list.length;k++){
     const w=list[k];if(w.some(j=>!caps[j]||(t[i]&t[j])))continue;
     for(const j of w)caps[j]--;rec(i+1,[...opts,w],k);for(const j of w)caps[j]++;
    }
   }
   rec(q,[],0);
  });
 }
 totals.push({p,profiles:profiles.size,bareCount,config,rank,max});
 
}
assert.deepEqual(totals.map(({config,max})=>[config,max]),[[33645,4],[9615,6],[2532,5],[351,5],[38,5]]);
console.log(JSON.stringify(totals,null,2));
