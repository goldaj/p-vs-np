// Run with Node.js. Independent finite audit of the top-degree equation.
const cols=[];
for(let i=0;i<6;i++) for(let j=i+1;j<6;j++) for(let k=j+1;k<6;k++) cols.push([i,j,k]);
const permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function det(rows,C) {
  return permutations.reduce((d,p)=>d^p.reduce((x,k,i)=>x&((rows[i]>>C[k])&1),1),0);
}
const pivot=x=>31-Math.clz32(x&-x);
const masks=new Map();
for(let a=1;a<64;a++) for(let b=1;b<64;b++) for(let c=1;c<64;c++) {
  const i=pivot(a), j=pivot(b), k=pivot(c);
  if (!(i<j&&j<k)||(a>>j&1)||(a>>k&1)||(b>>k&1)) continue;
  const signature=cols.reduce((z,C,t)=>z|(det([a,b,c],C)<<t),0);
  if (!signature||masks.has(signature)) throw Error("degenerate or repeated signature");
  masks.set(signature,[a,b,c]);
}
const target=(1<<cols.findIndex(c=>String(c)==="0,1,2"))|(1<<cols.findIndex(c=>String(c)==="3,4,5"));
const pairs=[];
for (const [s,M] of masks) {
  const complement=target^s;
  if (s<complement&&masks.has(complement)) pairs.push([M,masks.get(complement)]);
}
const result={spaces:masks.size,pairs};
if (JSON.stringify(result)!==JSON.stringify({spaces:1395,pairs:[[[1,2,4],[8,16,32]]]}))
  throw Error(JSON.stringify(result));
console.log(JSON.stringify(result));
