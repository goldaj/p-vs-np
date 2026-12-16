const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const bit=(x)=>{let n=0;for(;x;x&=x-1)n++;return n};
const allowed=(2**30-1)^1;
let masks=new Set([allowed]);
for(const l of M){const old=[...masks];for(const u of old)masks.add(u&~l)}
const types=new Map();
let surviving=0, arr=[];
for(const u of masks){if(M.some(x=>bit(x&u)>=4))continue;surviving++;
  let h=0,l=0,rm=0;M.forEach((v,i)=>{if((v&u)===0){h++;rm|=1<<i;l+=v&1}});
  let tag=[h,bit(u),l].join(',');const a=types.get(tag)||{n:0,c:Infinity,r:null};
  a.n++;if(u<a.c){a.c=u;a.r=rm}types.set(tag,a);
  if(tag==='6,9,2')arr.push([u,rm]);
}
arr.sort((a,b)=>a[0]-b[0]);const data={closed:masks.size,surviving,types:[...types.keys()].sort().map(k=>[k,types.get(k)]),sixNineTwo:arr};
const U=[(1|(1<<25)), M.reduce((r,x,i)=>r|((x&(1|(1<<25)))===0?1<<i:0),0)];
const V=[M.reduce((c,x,i)=>c&((12894>>i&1)?~x:0x3fffffff),0x3fffffff),12894];
const d=M.map((_,i)=>3-(U[1]>>i&1)-(V[1]>>i&1));
const limit=[608,d.reduce((a,b,i)=>a+(M[i]&1?b:0),0),d.reduce((a,b,i)=>a+(M[i]&1?0:b),0)];
const table=[...types.entries()].map(([key])=>key.split(',').map(Number)).sort((a,b)=>b[0]*b[1]-a[0]*a[1]||b[2]-a[2]||a[0]-b[0]||a[1]-b[1]);
const memo=new Map();let visited=0;
function search(k,A,L,R,n0,f){
  if(k===0)return A===608&&L===limit[1]&&R===limit[2]&&f?[]:null;
  const key=[k,A,L,R,n0,+f].join(',');if(memo.has(key))return memo.get(key);visited++;
  for(const [h,w,l] of table){
    if(n0===2&&l===0)continue;
    const rest=search(k-1,Math.min(608,A+h*w),Math.min(limit[1],L+l),Math.min(limit[2],R+h-l),n0+Number(l===0),f||h===6&&w===9);
    if(rest){const res=[[h,w,l],...rest];memo.set(key,res);return res;}
  }memo.set(key,null);return null;
}
const dpWitness=search(12,0,0,0,0,false);
function details(x) {
 const cand=x.map(j=>arr[j]);let cov=0, deficit=0, missed=[];
 for(let i=0;i<M.length;i++){let c=0,k=0;for(const [v,r] of [U,V,...cand])if(r>>i&1){c|=v;k++}
    const m=allowed&~M[i]&~c;
    if(m){for(let j=1;j<30;j++)if(m>>j&1)missed.push([i,j]);}
    deficit+=Math.max(0,3-k);cov+=bit(c&allowed);
 }
 return {cov,deficit,missed};
}
let seed=232281, I=x=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%x};
let best=null;
for(let repeat=0;repeat<32;repeat++){
 let x=[];while(x.length<12){const j=I(arr.length); if(!x.includes(j))x.push(j)}
 let sc=details(x), raw=s=>s.cov-40*s.deficit;
 for(let tt=0;tt<1400;tt++){const k=I(12),j=I(arr.length);if(x.includes(j))continue;const old=x[k];x[k]=j;const z=details(x);
 if(raw(z)>=raw(sc)){sc=z;}else{x[k]=old;}
 if(!best||raw(sc)>raw(best.score))best={score:sc,indices:[...x]};
 }
}
Object.assign(data,{U,V,d,limit,dpWitness,visited,lift:best});

if(data.closed!==309417||data.surviving!==264916||data.types.length!==82||data.limit.join(',')!=='608,15,36'||data.dpWitness.length!==12||data.lift.score.deficit!==0||data.lift.score.cov!==485||data.lift.score.missed.length!==95) throw new Error('audit mismatch');
console.log(JSON.stringify({closed:data.closed,surviving:data.surviving,types:data.types,limit:data.limit,dpWitness:data.dpWitness,expandedStates:data.visited,certificate:{boxes:data.lift.indices.map(j=>data.sixNineTwo[j]),...data.lift.score}},null,2));
