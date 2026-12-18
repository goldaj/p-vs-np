// Run: node deficit-one.mjs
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
const rows=[];
for(const [a,b] of [[4,11],[11,4]])for(let x=0;x<=2;x++)for(let y=0;y<12-x;y++){
 const z=12-x-y,slack=8;
 const rneed=new Array(24).fill(24),rreq=rneed.map((_,i)=>i<9);
 const r=solve([[x,15,3*x],[y,9,5*y],[z,5,9*z],[1,b,a]],rneed,rreq,slack,true);
 let both=[];
 if(r)for(let z0=0;z0<=3;z0++){
  const cneed=[...new Array(6).fill(20),...new Array(24).fill(19)], creq=cneed.map((_,i)=>i<z0||(i>=6&&i<6+5-z0));
  const c=solve([[x,3,15*x],[y,5,9*y],[z,9,5*z],[1,a,b]],cneed,creq,slack,false);
  if(c)both.push({z0,c});
 }
 rows.push({a,b,x,y,z,row:!!r,both,witness:r});
}
return rows;
})();
console.log(JSON.stringify({profiles:rows.length,rowFeasible:rows.filter(x=>x.row).map(({a,b,x,y,z})=>[a,b,x,y,z]),jointFeasible:rows.filter(x=>x.both.length).length,openingThroughCounts:[0,1,2,3]},null,2));
