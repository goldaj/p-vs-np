// Validate the monotone cofactor formula exhaustively for <=3 inputs,
// and check the readout of the forced-exit circuit on all four assignments.
// Main simulation and costs are proved in the written report, not by enumeration.
let monotone=0, partitions=0, assignments=0;
for(let n=1;n<=3;n++){
 const N=1<<n;
 for(let f=0;f<(1<<N);f++){
  const F=x=>((f>>x)&1)===1;
  let ok=true; for(let x=0;x<N;x++)for(let y=0;y<N;y++)
   if((x&y)===x&&F(x)&&!F(y))ok=false;
  if(!ok)continue;
  monotone++;
  for(let K=0;K<N;K++){
   partitions++;
   for(let x=0;x<N;x++){
    let ans=false;
    for(let a=K;;a=(a-1)&K){
     if((a&x)===a&&F(a|(x&~K)))ans=true;
     if(a===0)break;
    }
    if(ans!==F(x))throw Error("specialization mismatch");
    assignments++;
   }
  }
 }
}
const C=(a,b)=>(a&&b)||(!a&&(a||b));
for(const a of [false,true])for(const b of [false,true])
 if(C(a,b)!==b)throw Error("forced example function mismatch");
const x=[false,true], y=[true,false];
const rootLeft=([a,b])=>a&&b, rootRight=([a,b])=>!a&&(a||b);
if(rootLeft(x)||!rootRight(x)||rootRight(y)||!(y[0]||y[1])||!y[0]||x[0])throw Error("bad forced pair");
console.log({monotone,partitions,assignments,forcedExit:true});
