// Run: node deficits-two-four.mjs
const rows=(()=>{
function solve(types,need,required,slack,isRow){
 const max=types.map(x=>x[0]), weights=types.map(x=>x[1]), goals=types.map(x=>x[2]);
 const pools={};
 for(const d of new Set(need))for(const must of [false,true]){
  const R=[];
  function rec(S,n,s){if(n===types.length){if(s>=d&&s<=d+slack&&(!isRow||S[0]!==1||s!==d))R.push([S,s]);return;}
   const l=(must&&n===2)?1:0,cap=isRow&&n===0?Math.min(max[n],1):max[n];
   for(let j=l;j<=cap&&s+j*weights[n]<=d+slack;j++)rec([...S,j],n+1,s+j*weights[n]);}
  rec([],0,0);R.sort((a,b)=>a[1]-b[1]);pools[d+"-"+must]=R;
 }
 const M=new Set(),pref=need.reduce((a,x)=>(a.push(a.at(-1)+x),a),[0]);
 function bt(i,S){
  if(i===need.length)return S.every(x=>x===0)?[]:null;
  const slots=need.length-i,score=S.reduce((a,x,j)=>a+x*weights[j],0);
  if(S.some((x,j)=>x>slots*max[j])||score<pref.at(-1)-pref[i]||score>pref.at(-1)-pref[i]+slack)return null;
  let key=i+"-"+S.join(",");if(M.has(key))return null;
  for(const [p,l] of pools[need[i]+"-"+required[i]]){
   const R=S.map((x,j)=>x-p[j]);if(R.some(x=>x<0))continue;
   const ans=bt(i+1,R);if(ans!==null)return [p,...ans];
  }
  M.add(key);return null;
 }
 return bt(0,goals);
}

const shapes=[[4,11,1],[11,4,1],[3,14,3],[6,7,3],[7,6,3]],rows=[];
const cneed=[...new Array(6).fill(20),...new Array(24).fill(19)],rneed=new Array(24).fill(24),rreq=rneed.map((_,i)=>i<9);
function extras(i,delta,counts){
 if(i<shapes.length){for(let j=0;j*shapes[i][2]<=delta;j++)extras(i+1,delta-j*shapes[i][2],[...counts,j]);return;}
 if(delta)return;
 const d=shapes.reduce((a,[x,y,d],i)=>a+d*counts[i],0),slack=9-d;if(d<2||d>4)return;
 const total=counts.reduce((a,b)=>a+b,0),xtypes=shapes.map(([a,b],i)=>[a,b,counts[i]]).filter(x=>x[2]);
 for(let x=0;x<=Math.floor(slack/3);x++)for(let y=0;y<13-total-x;y++){
  const z=13-total-x-y;
  const types=[[3,15,x],[5,9,y],[9,5,z],...xtypes],rt=types.map(([a,b,c])=>[c,b,a*c]),ct=types.map(([a,b,c])=>[c,a,b*c]);
  const r=solve(rt,rneed,rreq,slack,true);let both=[];
  if(r)for(let z0=0;z0<=3;z0++){const creq=cneed.map((_,i)=>i<z0||(i>=6&&i<6+5-z0));
   const c=solve(ct,cneed,creq,slack,false);if(c)both.push({z0,c});}
  rows.push({types,d,row:!!r,both,witness:r});
 }
}
for(let d=2;d<=4;d++)extras(0,d,[]);
return rows;
})();
for(const d of [2,3,4]) console.log(JSON.stringify({d,profiles:rows.filter(o=>o.d===d).length,rows:rows.filter(o=>o.d===d&&o.row).length,both:rows.filter(o=>o.d===d&&o.both.length).map(x=>[x.types,x.both.map(y=>y.z0)])}));
