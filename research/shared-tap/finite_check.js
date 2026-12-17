"use strict";
let total=0,runs=[];
for(const [label,B,E,A] of [["invariant",[2n,0n],[-1n,2n],[[-1n,0n],[2n,2n]]],["pair-only",[2n,0n],[-1n,0n],[[-1n,2n],[2n,0n]]]]) {
 let h=[];
 for(let mask=0;mask<16;mask++){
  let s=0;for(let i=0;i<4;i++)s+=mask>>i&1;
  let x=B.map(q=>q*16n),v=[];
  for(let i=0;i<s;i++){
   let p=E.map(q=>q*16n);
   for(let j=0;j<i;j++)p=p.map((q,k)=>{
     const raw=A[k][0]*v[j][0]+A[k][1]*v[j][1];
     if(raw%2n!==0n)throw Error("bad scale");
     return q+raw/2n;
   });
   v.push(p);x=x.map((q,k)=>q+p[k]);
  }
  const good=x[0]===32n/(2n**BigInt(s));
  if(label==="invariant"&&!good||label==="pair-only"&&good!==(s<=2))throw Error([label,mask,s]);
  total++;h[s]=x[0].toString()+"/32";
 }
 runs.push([label,h]);
}
console.log(JSON.stringify({total,runs}));
