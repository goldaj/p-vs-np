// Run with Node.js. F9=F3[i]/(i^2-2) encoded by x+3y, primitive g=1+i.
const add=(x,y)=>(x%3+y%3)%3+3*((x/3|0)+(y/3|0))%9;
const mul=(x,y)=>((x%3)*(y%3)+2*(x/3|0)*(y/3|0))%3+3*(((x%3)*(y/3|0)+(y%3)*(x/3|0))%3);
const dir=[[1,4],[4,6],[6,7],[2,8],[7,2],[5,1],[3,5],[8,3]];
const scales=[1,4,6,7], rows=[], histogram={};
for(let y=1;y<9;y++)for(let z=1;z<9;z++){
 const labels=dir.flatMap(([u,v],j)=>{const Y=mul(y,u),Z=mul(z,v),d=add(add(1,Y),Z);
 const q=add(mul(d,d),mul(2,mul(Y,Z)));let p=scales.findIndex(s=>mul(mul(s,s),q)===4);
 return p<0?[]:[[j,p]];});
 const n=labels.length; histogram[n]=(histogram[n]||0)+1;
 rows.push({ratio:[y,z],labels});
}
if(histogram[4]!==32||histogram[5]!==32)throw Error('wrong relaxation');
// First complex character of the tight-fiber phase balance equations.
const chosen=[[1,4],[1,5],[1,7],[1,8],[2,4],[2,7],[2,8],[3,8]];
const g=[[1,0],[0,1],[-1,0],[0,-1]];
const matrix=chosen.map(([y,z])=>{
  const row=rows.find(({ratio})=>ratio[0]===y&&ratio[1]===z);
  if(row.labels.length!==4)throw Error('not tight');
  const phase=new Map(row.labels);
  return Array.from({length:8},(_,j)=>phase.has(j)?g[phase.get(j)]:[0,0]);
});
let sum=[0,0];
function expand(i, mask, u, v, sign) {
  if(i===8){sum[0]+=sign*u;sum[1]+=sign*v;return;}
  for(let j=0;j<8;j++){
    const [x,y]=matrix[i][j];
    if((mask&(1<<j))||(!x&&!y))continue;
    let inversions=0;
    for(let k=j+1;k<8;k++)inversions+=((mask>>k)&1);
    expand(i+1, mask|(1<<j), u*x-v*y, u*y+v*x, inversions%2 ? -sign:sign);
  }
}
expand(0,0,1,0,1);
if(sum[0]!==16||sum[1]!==0)throw Error('wrong Gaussian determinant '+sum);
console.log(JSON.stringify({chosen, matrix, determinant:sum}));
