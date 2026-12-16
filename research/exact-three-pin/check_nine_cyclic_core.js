// Node.js, BigInt. See WIDTH_FOUR_NINE_CYCLIC_CORE.md.
const pop=m=>{let n=0;while(m){m&=m-1n;n++;}return n};
const key=(s,v)=>512*s+v;
const rot=m=>((m<<1)&511)|(m>>8);
const cand=[], dict=new Map();
for(let s=1;s<=511;s++)if(pop(BigInt(s))===4)
 for(let v=s;v;v=(v-1)&s){
  let c=0n;for(let x=1;x<512;x++)if((x&s)===v)c|=1n<<BigInt(x);
  const a={s,v,c}; cand.push(a);dict.set(key(s,v),a);
 }
const byPoint=Array.from({length:512},(_,x)=>cand.filter(a=>(x&a.s)===a.v));
const pt=new Map(Array.from({length:512},(_,x)=>[1n<<BigInt(x),x]));
const seen=new Set(), orb=[];
for(const a of cand){
 if(seen.has(a))continue;
 let S=a.s,V=a.v,L=[],U=0n;
 do{let z=dict.get(key(S,V)); if(!z)throw Error('rotate');
  seen.add(z);L.push(z);U|=z.c; S=rot(S); V=rot(V);
 }while(S!==a.s||V!==a.v);
 if(L.length!==9)throw Error('nonfull orbit');orb.push({L,U});
}
const all=(1n<<512n)-2n;
let count=0,survivors=0,minMissing=511,pairsExamined=0,W9=null,W10=null;
for(let i=0;i<orb.length;i++)for(let j=i+1;j<orb.length;j++){
  const m=all^(orb[i].U|orb[j].U), n=pop(m);count++;minMissing=Math.min(minMissing,n);
  if(n>64)continue;survivors++;
  const used=new Set([...orb[i].L,...orb[j].L]);const a0=pt.get(m&-m);if(a0===undefined)throw Error('core unexpectedly covers all');
  for(const a of byPoint[a0]){
    if(used.has(a))continue;const m1=m&~a.c;const b0=pt.get(m1&-m1);if(b0===undefined)throw Error('19-cover');
    for(const b of byPoint[b0]){
      if(a===b||used.has(b))continue;pairsExamined++;if(m1&~b.c)continue;
      const W=[...used,a,b].map(z=>[z.s,z.v]);
      if(!W10)W10=W;
      if(!(a.s&b.s)&&!W9)W9=W;
    }
  }
}
console.log(JSON.stringify({orbits:orb.length,count,survivors,minMissing,pairsExamined,W9,W10}));
