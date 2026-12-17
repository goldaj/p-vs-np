// Node 20+: exhaustive odd-slice masks for r=4 and r=5.
const parity=(x)=>{let b=0;for(;x;x&=x-1)b^=1;return b};
for(const r of [4,5]){
 const size=1<<r, odd=[];
 for(let x=0;x<size;x++)if(parity(x))odd.push(x);
 let checked=0;
 for(let gmask=0;gmask<(1<<odd.length);gmask++){
  let ones=0;for(let v=gmask;v;v&=v-1)ones++;
  if(ones*2!==odd.length)continue;
  const g=Uint8Array.from({length:size},(_,x)=>(x^(x>>1))&1);
  odd.forEach((x,j)=>g[x]=(gmask>>j)&1);
  const F=Uint8Array.from({length:2*size},(_,x)=>g[x&(size-1)]^((x>>r)*parity(x&(size-1))));
  for(let i=0;i<=r;i++){
   const h=[0,0,0,0];
   for(let x=0;x<F.length;x++) if(!(x&(1<<i)))h[2*F[x]+F[x|(1<<i)]]++;
   if(!h.every(c=>c===F.length/8))throw Error(JSON.stringify({gmask,i,h}));
  }
  checked++;
 }
 console.log(JSON.stringify({r,checked}));
}
