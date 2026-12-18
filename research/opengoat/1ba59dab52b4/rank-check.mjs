// Run: node rank-check.mjs
import assert from "node:assert/strict";
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const N=M.slice(1).map(m=>Array.from({length:30},(_,j)=>1-((m>>j)&1)));
for(let i=0;i<24;i++)for(let j=0;j<24;j++)assert.equal(N[i].reduce((r,x,k)=>r+x*N[j][k],0),i===j?24:19);
function rank(A,p){
 const B=A.map(a=>[...a]);let rank=0;
 for(let j=0;j<B[0].length&&rank<B.length;j++){
  const i=B.findIndex((a,k)=>k>=rank&&a[j]!==0);
  if(i<0)continue;
  [B[i],B[rank]]=[B[rank],B[i]];
  const inv=Array.from({length:p},(_,x)=>x).find(x=>(x*B[rank][j])%p===1);
  for(let k=j;k<B[0].length;k++)B[rank][k]=(B[rank][k]*inv)%p;
  for(let h=rank+1;h<B.length;h++){const c=B[h][j];for(let k=j;k<B[0].length;k++)B[h][k]=((B[h][k]-c*B[rank][k])%p+p)%p;}
  rank++;
 }
 return rank;
}
const r3=rank(N,3),ones=N.flat().reduce((a,b)=>a+b,0);
assert.equal(r3,24);assert.equal(ones,576);
console.log(JSON.stringify({retainedRows:24,columns:30,ones,rankOverF3:r3,rankOverQ:r3,minTotalAreaWith13:ones+r3-13,maxAreaUnderCap45:13*45},null,2));
