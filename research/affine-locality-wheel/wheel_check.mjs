let tests=0;
for(const L of [3,5,7]){
 const edges=Array.from({length:2*L},(_,i)=>i<L?[i,(i+1)%L]:[i-L,L]);
 const mask=new Set();
 for(let x=0;x<3**(L+1);x++){
  const c=Array.from({length:L+1},(_,i)=>Math.floor(x/3**i)%3);
  let w=0;
  for(let i=0;i<edges.length;i++){
   const [a,b]=edges[i];
   if(c[a]!==c[b])w|=1<<i;
  }
  mask.add(w);
 }
 const all=(1<<(2*L))-1;
 if(mask.has(all))throw Error("wheel");
 for(let i=0;i<2*L;i++){
  if(!mask.has(all^(1<<i)))throw Error("not critical");
  tests++;
 }
}
if(tests!==30)throw Error(tests);
console.log(tests);
