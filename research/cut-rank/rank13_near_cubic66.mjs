import assert from "node:assert/strict";
const pop=n=>{let s=0;while(n){n&=n-1;s++;}return s;};
function comb(a,k,cb,t=0,q=[]){if(q.length===k)return cb(q);for(let i=t;i<=a.length-(k-q.length);i++)comb(a,k,cb,i+1,[...q,a[i]]);}
function perm(a,cb,b=[]){if(!a.length)return cb(b);for(let i=0;i<a.length;i++)perm(a.filter((_,k)=>k!==i),cb,[...b,a[i]]);}
const totals=[];
for(const df of [0,1]) for(let p=7+df;p<=9;p++){
 const q=13-p,h=p-7-df,m=30+df-2*p,qmask=(1<<q)-1;
 const H=(1<<h)-1,D=1<<h,X=2<<h,Y=4<<h;
 const P=Array.from({length:q},(_,i)=>i), V=Array.from({length:p},(_,i)=>i+q), pos=[...P,...V], pp=[], vp=[];comb(P,2,x=>pp.push(x));comb(V,2,x=>vp.push(x));
 const triples=Array.from({length:8192},(_,x)=>x).filter(x=>pop(x)===3&&pop(x&qmask)<=3*q-m+df);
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
   if(r>3*q-m+df||ts.some(u=>pop(u&k)>1))continue;
   heavy(i+1,[...ts,k],r);
  }
 }
 heavy(0,[],0);
 const marked=new Map();
 for(const t of profiles.values())comb(pos,df,ds=>{
  if(df===2&&(t[ds[0]]&t[ds[1]]))return;
  for(let e=0;e<=df;e++){
   const z=3*q-ds.filter(i=>i<q).length-m+e-t.slice(0,q).reduce((a,b)=>a+pop(b),0);
   if(z<0||z>pp.length)continue;
   comb(vp,e,xs=>{
    if(xs.some(x=>(t[x[0]]&t[x[1]])||x.every(i=>ds.includes(i))))return;
    const u=t.map((v,k)=>v+D*ds.includes(k)+X*(xs[0]?.includes(k)??false)+Y*(xs[1]?.includes(k)??false));
    if(u.some((v,i)=>(i<q?3:2)-pop(v)<0))return;
    const canon=[...u.slice(0,q).sort((a,b)=>a-b),...u.slice(q).sort((a,b)=>a-b)];
    marked.set(canon.join(","),canon);
   });
  }
 });
 let bareCount=0,config=0,rank=0,max=0;
 for(const t of marked.values()){
  const xids=[V.filter(i=>t[i]&X),V.filter(i=>t[i]&Y)].filter(x=>x.length), e=xids.length;
  const z=3*q-t.slice(0,q).filter(x=>x&D).length-m+e-t.slice(0,q).reduce((a,b)=>a+pop(b&H),0);
  if(z<0||z>pp.length)continue;
  comb(pp,z,bare=>{
   if(bare.some(([i,j])=>t[i]&t[j]&(H|D)))return;
   const caps=t.slice(0,q).map(x=>3-pop(x));
   for(const [i,j] of bare){caps[i]--;caps[j]--;}
   if(caps.some(x=>x<0))return;bareCount++;
   function rec(i,opts,previous){
    if(i===13){
     assert(caps.every(x=>x===0));config++;
     const M=Array(13).fill(0);
     for(let j=q;j<13;j++)M[j]|=1<<(j-q);
     for(let j=0;j<13;j++)for(let k=0;k<h;k++)if(t[j]>>k&1)M[j]|=1<<(p+k);
     let k=p+h, xmask=0;
    for(const ids of xids){xmask|=1<<k;for(const j of ids)M[j]|=1<<k;k++;}
     for(const [a,b] of bare){M[a]|=1<<k;M[b]|=1<<k;k++;}
     for(let j=q;j<13;j++)for(const a of opts[j-q]){M[j]|=1<<k;M[a]|=1<<k;k++;}
     assert.equal(k,23);
     const v=new Uint32Array(8192);
     for(let s=1;s<8192;s++){const low=s&-s;v[s]=v[s^low]^M[31-Math.clz32(low)];if(!v[s])return;}
     rank++;
     let hits=0;
     for(let s=1;s<8192;s++){const y=v[s];if((s&(s-1))!==0&&!(y&xmask)&&pop(y)===3&&M.every(r=>pop(r&y)<=1))hits++;}
     max=Math.max(max,hits);
     return;
    }
    const rem=2-pop(t[i]), list=rem===2?pp:rem===1?P.map(j=>[j]):[[]];
    const start=i===q||t[i]!==t[i-1]?0:previous;
    for(let k=start;k<list.length;k++){
     const w=list[k];if(w.some(j=>!caps[j]||(t[i]&t[j]&(H|D))))continue;
     for(const j of w)caps[j]--;rec(i+1,[...opts,w],k);for(const j of w)caps[j]++;
    }
   }
   rec(q,[],0);
  });
 }
 totals.push({ones:69-df,p,profiles:profiles.size,marked:marked.size,bareCount,config,rank,max}); console.log(JSON.stringify(totals.at(-1)));
 
}

assert.deepEqual(totals.map(({config,max})=>[config,max]),[[16290,3],[3778,4],[666,7],[10162,4],[1906,6]]);
console.log(JSON.stringify(totals,null,2));
