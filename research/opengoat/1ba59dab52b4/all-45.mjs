// Usage: node survey.mjs
const orbit=(()=>{
const mod=x=>(x+50)%5, pts=Array.from({length:25},(_,i)=>[i%5,(i/5)|0]);
const pc=i=>{let n=0;for(;i;i&=i-1)n++;return n;};
const points=x=>pts.flatMap((_,i)=>x&(1<<i)?[i]:[]);
const pmask=(1<<25)-2;
const M=[];
for(let a=-1;a<5;a++)for(let b=0;b<5;b++)M.push(pts.reduce((s,[x,y],i)=>s|((a<0?x===b:y===mod(a*x+b))?(1<<i):0),0));
const L=new Map(M.map((m,i)=>[m,i]));
let GL=[];
for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++)if(mod(a*d-b*c)){
 const p=pts.map(([x,y])=>mod(a*x+b*y)+5*mod(c*x+d*y));
 const l=M.map(v=>L.get(points(v).reduce((s,i)=>s|(1<<p[i]),0)));
 if(l.some(x=>x===undefined))throw Error();GL.push({p,l});}
const rowOptions=new Map();let total=0;let census={};
function choose(C,hits,i,k){
 if(k===0){const v=pmask&~hits,sz=pc(v);if(sz<9)return;let R=new Set();
 if(sz===9)R.add(v);else if(sz===10){for(const z of points(v))R.add(v&~(1<<z));}else throw Error("over 10");
 rowOptions.set(C,R);total+=R.size;census[sz]=(census[sz]??0)+1;return;}
 for(;i<=30-k;i++)if(pc(pmask&~(hits|M[i]))>=9)choose(C|(1<<i),hits|M[i],i+1,k-1);}
choose(0,0,0,5);
const lineids=v=>Array.from({length:30},(_,i)=>i).filter(i=>v&(1<<i));
const orbits=[];
for(const [C,R] of rowOptions)while(R.size){
 const P=R.values().next().value,ps=points(P),cs=lineids(C),images=new Set();
 for(const {p,l} of GL){
  const q=ps.reduce((s,i)=>s|(1<<p[i]),0),u=cs.reduce((s,i)=>s|(1<<l[i]),0);
  if(!rowOptions.has(u))throw Error();
  rowOptions.get(u).delete(q);images.add(q+"/"+u);
 }
 const on0=cs.filter(j=>M[j]&1).length,layout=Array.from({length:6},(_,i)=>cs.filter(j=>(j/5|0)===i).length).filter(x=>x).sort((a,b)=>a-b).join("");
 orbits.push({P,C,rows:ps,cols:cs,size:images.size,stab:GL.length/images.size,on0,layout});
}
if(orbits.reduce((v,o)=>v+o.size,0)!==total)throw Error();
const official=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const pointStdToOfficial=pts.map(([x,y])=>x+5*mod(x-y));
const origCols=Array.from({length:30},(_,j)=>official.reduce((s,q,i)=>s|(((q>>j)&1)<<i),0));
const cStdToOfficial=M.map(line=>origCols.indexOf(points(line).reduce((s,i)=>s|(1<<pointStdToOfficial[i]),0)));
if(new Set(cStdToOfficial).size!==30||cStdToOfficial.includes(-1))throw Error("official incidence mapping");
const mapMask=(m,p)=>p.reduce((s,i,j)=>(m&(1<<j))?s|(1<<i):s,0);
for(const o of orbits){o.officialRows=mapMask(o.P,pointStdToOfficial);o.officialColumns=mapMask(o.C,cStdToOfficial);}
return {total,census,pointStdToOfficial,cStdToOfficial,orbits};
})();
const marginal=(()=>{
function solve(types,need,required){
 const max=types.map(x=>x[0]), weights=types.map(x=>x[1]), goals=types.map(x=>x[2]);
 const choices={};for(const d of new Set(need)){
 const out=[];for(let x=0;x<=max[0];x++)for(let y=0;y<=max[1];y++)for(let z=0;z<=max[2];z++){
  let a=x*weights[0]+y*weights[1]+z*weights[2];if((d!==24||x<=1&&!(x===1&&a===24))&&a>=d&&a<=d+9)out.push([x,y,z]);}choices[d]=out;
 }
 const M=new Set(),pref=need.reduce((a,x)=>(a.push(a.at(-1)+x),a),[0]);
 function bt(i,S){
  if(i===need.length)return S.every(x=>x===0)?[]:null;
  const slots=need.length-i,score=S.reduce((a,x,j)=>a+x*weights[j],0);
  if(S.some((x,j)=>x>slots*max[j])||score<pref.at(-1)-pref[i]||score>pref.at(-1)-pref[i]+9)return null;
  let key=i+"-"+S.join(",");if(M.has(key))return null;
  for(const p of choices[need[i]]){if(required[i]&&p[2]===0)continue;
   const R=S.map((x,j)=>x-p[j]);if(R.some(x=>x<0))continue;
   const ans=bt(i+1,R);if(ans!==null)return [p,...ans];
  }
  M.add(key);return null;
 }
 return bt(0,goals);
}
const out=[]; for (const z0 of [0,1,2,3]){const rows=[],rneed=new Array(24).fill(24),creq=[...Array.from({length:6},(_,i)=>i<z0),...Array.from({length:24},(_,i)=>i<5-z0)],cneed=[...new Array(6).fill(20),...new Array(24).fill(19)],rreq=rneed.map((_,i)=>i<9); for(let x=0;x<13;x++)for(let y=0;y<13-x;y++){const z=13-x-y;const r=solve([[x,15,3*x],[y,9,5*y],[z,5,9*z]],rneed,rreq); const c=r?solve([[x,3,15*x],[y,5,9*y],[z,9,5*z]],cneed,creq):null;rows.push({x,y,z,row:!!r,col:!!c,witness:c?{r,c}:null});}out.push({z0,row:rows.filter(o=>o.row).length,both:rows.filter(o=>o.col)});} return out;
})();
const pairs=(()=>{
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
function pc(i){i=i-((i>>>1)&0x55555555);i=(i&0x33333333)+((i>>>2)&0x33333333);return (((i+(i>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
const mask=(1<<30)-1;

const T=[];
for(let i=1;i<25;i++)for(let j=i+1;j<25;j++)for(let k=j+1;k<25;k++){
 const R=(1<<i)|(1<<j)|(1<<k),C=mask&~(M[i]|M[j]|M[k]);
 if(pc(C)===15)T.push({R,C});}
const cnt={},stats={};
for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++){
 const a=T[i],b=T[j],r=pc(a.R&b.R),c=pc(a.C&b.C),key=r+"/"+c;
 cnt[key]=(cnt[key]??0)+1;
 const s=stats[r]??{min:100,max:0,cap9:0};s.min=Math.min(s.min,c);s.max=Math.max(s.max,c);s.cap9+=+(r*c<=9);stats[r]=s;
}
return {N:T.length,cnt,stats};
})();
console.log(JSON.stringify(marginal.map(({z0,row,both})=>({z0,row,both:both.length})),null,2));
