import assert from 'node:assert/strict';
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const idx=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>x&(1<<i));
const col=R=>R.reduce((a,i)=>a&~M[i],(1<<30)-1);
const rows=C=>Array.from({length:25},(_,i)=>i).filter(i=>(M[i]&C)===0);
const A=[0,1,5,6,13,23],S=[0,1,2,5,6,7,15,17],T=[0,2,7,15,17],U=[1,2,7,15,17],D=[A,S,T,U],C=D.map(col);
D.forEach((R,k)=>assert.deepEqual(rows(C[k]),R));
assert.deepEqual(C.map(a=>idx(a,30).length),[9,6,9,9]);
assert.deepEqual(idx(C[0],30),[2,4,7,8,12,19,23,24,28]);
assert.equal(new Set(idx(C[1],30).map(j=>Math.floor(j/5))).size,4);
const degree=i=>D.filter(R=>R.includes(i)).length;
assert.equal(Math.max(...Array.from({length:25},(_,i)=>degree(i))),3);
const subset=S.filter(i=>degree(i)===3);
assert.deepEqual(subset,[0,1,2,7,15,17]);
const incidences=subset.reduce((s,i)=>s+D.filter((R,k)=>k!==1&&R.includes(i)&&idx(C[k],30).length>=8).length,0);
assert.equal(incidences,12);
let total=0,covered=0;let miss=[];
for(let i=0;i<25;i++)for(let j=0;j<30;j++)if(!(M[i]&(1<<j))){
 total++;if(D.some((R,k)=>R.includes(i)&&(C[k]&(1<<j))))covered++;else miss.push([i,j]);}
assert.equal(total,600);assert.equal(covered,116);assert.deepEqual(miss[0],[0,6]);
console.log({total,covered,subset,incidences});
