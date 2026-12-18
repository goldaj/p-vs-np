// Run: node verify.js PAIR_CERTIFICATE.json
"use strict";
function certify(X){
 const M=X.matrix, all=(1<<25)-1;
 if(M.length!==25||M.some(x=>!Number.isSafeInteger(x)||x<=0||x>=1<<30))throw Error("matrix");
 const clear=Array.from({length:30},(_,j)=>M.reduce((a,m,i)=>a|((m>>j&1)^1)<<i,0));
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0xf0f0f0f)*0x1010101)>>>24;}
 if(clear.map(pop).reduce((a,b)=>a+b)!==600||pop(clear[0])!==20)throw Error("matrix variant");
 const set=new Set([all]);
 for(let j=1;j<30;j++)for(const r of [...set])if(r&clear[j])set.add(r&clear[j]);
 const bits=x=>{const out=[];while(x){out.push(31-Math.clz32(x&-x));x&=x-1;}return out;};
 const col=r=>{let c=0;for(let j=1;j<30;j++)if((r&clear[j])===r)c|=1<<j;return c;};
 const refl=i=>5*Math.floor(i/5)+(5-i%5)%5;
 const reflMask=r=>bits(r).reduce((z,i)=>z|(1<<refl(i)),0);
 const perm=clear.map(r=>clear.indexOf(reflMask(r)));
 if(new Set(perm).size!==30||perm.some((j,i)=>j<0||perm[j]!==i)||perm[0]!==0||perm[25]!==25)
  throw Error("not the required automorphism");
 const permMask=c=>bits(c).reduce((a,j)=>a|(1<<perm[j]),0);
 const R=X.opened_rows,C=X.opened_cols;
 for(let k=0;k<4;k++)for(const i of bits(R[k]))if(M[i]&C[k])throw Error("invalid prefix");
 if([0,1].some(k=>reflMask(R[k])!==R[k]||permMask(C[k])!==C[k])||
    !set.has(R[2])||!set.has(R[3])||C[2]!==col(R[2])||C[3]!==col(R[3])||
    R[2]!==3238||R[3]!==243||pop(R[2])*pop(C[2])!==54||pop(R[3])*pop(C[3])!==42)
   throw Error("not the named pair or fixed prefix");
 const W=Array(775).fill(0n),used=new Set();
 for(const [i,p] of X.prices){
  if(!Number.isSafeInteger(i)||i<0||i>=775||!Number.isSafeInteger(p)||p<=0||used.has(i))throw Error("invalid sparse price");
  used.add(i);W[i]=BigInt(p);
 }
 let price=0n;
 for(let i=0;i<25;i++){
  price+=W[750+i]*BigInt(Math.max(0,3-R.reduce((z,r)=>z+(r>>i&1),0)));
  for(let j=1;j<30;j++)if(!(M[i]>>j&1)&&!R.some((r,b)=>(r>>i&1)&&(C[b]>>j&1)))price+=W[i*30+j];
 }
 let n42=0,n54=0,f42=0,f54=0,n=0,best=-1n,bestBox=null;
 for(const r of set){
  const c=col(r),a=pop(r)*pop(c);
  if(a===42){n42++;if(reflMask(r)===r)f42++;}
  if(a===54){n54++;if(reflMask(r)===r)f54++;}
  if(a<42||(r&clear[0])===r)continue;
  n++;
  let w=0n;const cols=bits(c);
  for(const i of bits(r)){
   w+=W[750+i];
   for(const j of cols)w+=W[i*30+j];
  }
  if(w>best){best=w;bestBox=[r,c];}
 }
 const ordered=n42*n54,fixed=f42*f54,orbits=(ordered+fixed)/2;
 if(n42!==96560||n54!==700||f42!==280||f54!==20||orbits!==33798800||n!==169660||
    price!==251141n||best!==25002n||price<=10n*best)throw Error("audit mismatch");
 return {n42,n54,f42,f54,ordered,fixed,orbits,competitors:n,price:String(price),best:String(best),gap:String(price-10n*best),bestBox};
}

const fs=require("fs");
console.log(JSON.stringify(certify(JSON.parse(fs.readFileSync(process.argv[2]??"PAIR_CERTIFICATE.json","utf8")))));
