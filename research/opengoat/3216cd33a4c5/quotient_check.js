// Run with Node.js. The first dimension is codimension of the ambient affine flat.
function certification(r){
 const n=1<<r,universe=(1<<n)-1;
 function pc(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0xf0f0f0f)*0x1010101)>>>24;}
 const bits=m=>Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1);
 const sum=(m,k)=>bits(m).reduce((a,x)=>bits(k).reduce((b,y)=>b|1<<(x^y),a),0);
 const sub=Array.from({length:universe+1},(_,x)=>x).filter(m=>(m&1)&&pc(m)<=8&&sum(m,m)===m);
 const tab=sub.map(m=>sub.map(k=>sum(m,k)));
 const s=sub.length,inds=new Map(sub.map((x,i)=>[x,i])),hist={},high=[];let spanning=0;
 for(let a=0;a<s;a++)for(let b=a;b<s;b++)for(let c=b;c<s;c++){
  const A=sub[a],B=sub[b],C=sub[c],AB=tab[a][b],BC=tab[b][c],AC=tab[a][c];
  if((AB===universe?AB:tab[inds.get(AB)]?.[c]??sum(AB,C))!==universe)continue;
  spanning++;
  for(let y=0;y<n;y++){
   let k=y===0?4:0;
   for(const u of [A,B,C])if(u>>y&1)k-=16/pc(u);
   for(const u of [AB,BC,AC])if(u>>y&1)k+=64/pc(u);
   hist[k]=(hist[k]??0)+1;
   if(k>36)high.push({k,sizes:[pc(A),pc(B),pc(C)].sort((a,b)=>a-b),y,contains:[A,B,C].map(x=>Boolean(x>>y&1))});
  }
 }
 return {r,subspaces:s,spanning,hist,high};
}
const R=[3,4].map(certification);
if(R[0].spanning!==619||R[1].spanning!==39910||R[0].high.length!==8||Math.max(...Object.keys(R[1].hist).map(Number))!==28)throw Error(JSON.stringify(R));
console.log(JSON.stringify(R,null,2));
