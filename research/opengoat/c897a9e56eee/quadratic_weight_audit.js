// Run with Node.js. Audit all 2^22 degree-at-most-two truth tables in six bits.
const pairs=[];
for(let i=0;i<6;i++) for(let j=i+1;j<6;j++) pairs.push([i,j]);
const pairBits=Array.from({length:64},(_,x)=>pairs.reduce((r,[i,j],k)=>r|(((x>>i&1)&(x>>j&1))<<k),0));
const parity=x=>{x^=x>>8;x^=x>>4;return 0x6996>>(x&15)&1;};
const histogram={}, supports=new Set();
let minimum=0;
for(let Q=0;Q<32768;Q++){
  const w=Int16Array.from(pairBits,x=>1-2*parity(x&Q));
  for(let d=1;d<64;d*=2) for(let a=0;a<64;a+=2*d) for(let j=0;j<d;j++){
    const u=w[a+j],v=w[a+j+d];w[a+j]=u+v;w[a+j+d]=u-v;
  }
  for(let L=0;L<64;L++) for(let C=0;C<2;C++){
    const wt=(64-(C?-w[L]:w[L]))/2;
    histogram[wt]=(histogram[wt]??0)+1;
    if(wt!==16)continue;
    const support=[];
    for(let x=0;x<64;x++) if(parity(pairBits[x]&Q)^parity(x&L)^C) support.push(x);
    if(support.length!==16)throw Error("Walsh/pointwise mismatch");
    const translated=new Set(support.map(x=>x^support[0]));
    for(const x of translated)for(const y of translated)if(!translated.has(x^y))throw Error("nonaffine minimum word");
    supports.add(support.join(","));
    minimum++;
  }
}
const result={hist:histogram,min:minimum,distinct:supports.size};
if(JSON.stringify(result)!==JSON.stringify({hist:{"0":1,"16":2604,"24":291648,"28":888832,"32":1828134,
    "36":888832,"40":291648,"48":2604,"64":1},min:2604,distinct:2604})) throw Error(JSON.stringify(result));
console.log(JSON.stringify(result));
