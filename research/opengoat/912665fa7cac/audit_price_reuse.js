// Run verify.js first. Then: node audit_price_reuse.js PAIR_CERTIFICATE.json
"use strict";
function coverage(X){
 const M=X.matrix,all=(1<<25)-1;
 const clear=Array.from({length:30},(_,j)=>M.reduce((a,m,i)=>a|((m>>j&1)^1)<<i,0));
 const rs=new Set([all]);
 for(let j=1;j<30;j++)for(const r of [...rs])if(r&clear[j])rs.add(r&clear[j]);
 function pc(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0xf0f0f0f)*0x1010101)>>>24;}
 const mask=r=>{let c=0;for(let j=1;j<30;j++)if((r&clear[j])===r)c|=1<<j;return c;};
 const w=new Int32Array(775);let base=0;let rowOne=0;let sum=0;
 for(const [i,p] of X.prices){
  if(!Number.isSafeInteger(i)||i<0||i>=775||!Number.isSafeInteger(p)||p<=0||p>2**30||w[i])throw Error("price");
  sum+=p;
  let d;
  if(i>=750){const k=i-750;d=3-(X.opened_rows[0]>>k&1)-(X.opened_rows[1]>>k&1);if(d===1)rowOne|=1<<k;}
  else{const k=Math.floor(i/30),j=i%30;
   d=j>0&&!(M[k]>>j&1)&&!((X.opened_rows[0]>>k&1)&&(X.opened_cols[0]>>j&1))&&!((X.opened_rows[1]>>k&1)&&(X.opened_cols[1]>>j&1))?1:0;}
  if(d>0){w[i]=p;base+=d*p;}
 }
 if(!Number.isSafeInteger(sum)||sum>=2**45)throw Error("unsafe exact integer arithmetic");
 function dot(r,c,rr){let z=0;while(r){const i=31-Math.clz32(r&-r);r&=r-1;if(rr>>i&1)z+=w[750+i];let d=c;const k=i*30;while(d){const j=31-Math.clz32(d&-d);d&=d-1;z+=w[k+j];}}return z;}
 const A=[],B=[];
 for(const r of rs){const c=mask(r),a=pc(r)*pc(c);if(a!==54&&a!==42)continue;const z=[r,c,dot(r,c,all)];(a===54?A:B).push(z);}
 // Exact competitor maximum proved by verify.js on this unchanged certificate.
 const bar=250020;
 let strict=0,early=0,overlap=0,goodFirst=0,survivor=null;
 for(const [ar,ac,dA] of A){
  const top=base-dA;
  for(const [br,bc,dB] of B){
   const before=top-dB;
   if(before>bar){strict++;early++;survivor=[ar,br];}
   else if(before+Math.min(dA,dB)>bar && before+dot(ar&br,ac&bc,rowOne)>bar){strict++;overlap++;survivor=[ar,br];}
  }
 }
 if(A.length!==700||B.length!==96560||strict!==1||early!==1||overlap!==0||String(survivor)!=="3238,243")
  throw Error("not the independently checked fixture");
 return {first:A.length,second:B.length,pairs:A.length*B.length,strict,early,overlap,survivor,priceBeforeExtras:base,barrier:bar};
}

const fs=require("fs");
console.log(JSON.stringify(coverage(JSON.parse(fs.readFileSync(process.argv[2]??"PAIR_CERTIFICATE.json","utf8")))));
