// Run with Node.js. Compute exact distances of the eight target phase tables
// on every pair of affine 5-flats partitioning the six-dimensional cylinder.
function pop(n) { let c=0; for (;n;n&=n-1) c++; return c; }
function mask(predicate) { let n=0; for(let x=0;x<32;x++) if(predicate(x)) n|=1<<x; return n; }
const generators=[-1];
for(let i=0;i<5;i++){
  generators.push(mask(x=>(x>>i)&1));
  for(let j=i+1;j<5;j++) generators.push(mask(x=>((x>>i)&(x>>j)&1)));
}
const codes=[0];
for(const g of generators) for(let i=0,n=codes.length;i<n;i++) codes.push(codes[i]^g);
if(new Set(codes).size!==65536) throw Error("quadratic bank size");
const rows=[];
for(let mode=0;mode<8;mode++){
  const histogram={};
  for(let f=1;f<64;f++){
    let sum=0;
    for(let side=0;side<2;side++){
      let want=0,k=0;
      for(let x=0;x<64;x++) if((pop(x&f)&1)===side){
        const a=x&7,b=x>>3;
        const on=mode===0 ? (a===0||b===0) :
          ((a===0&&b!==0&&b!==mode)||(a!==0&&b===0));
        if(on) want|=1<<k;
        k++;
      }
      if(k!==32) throw Error("bad hyperplane");
      let distance=32;
      for(const q of codes) distance=Math.min(distance,pop(q^want));
      sum+=distance;
    }
    histogram[sum]=(histogram[sum]??0)+1;
  }
  if(histogram[7]!==14||histogram[11]!==49||Object.keys(histogram).length!==2)
    throw Error("phase count mismatch");
  rows.push({mode,histogram});
}
console.log(JSON.stringify({quadratics:codes.length,rows},null,2));
