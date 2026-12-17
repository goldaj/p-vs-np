// Run with Node.js. Finite check of simultaneous crossing and orientation counts.
for(let k=1;k<=16;k++){
 const r=Math.ceil(2*k/3), all=[];
 for(let a=0;a<2*k;a++)for(let b=a+r;b<=Math.min(a+2*k-r,2*k);b++){
  const c=Array.from({length:k},(_,i)=>Number(i>=a&&i<b)-Number(i+k>=a&&i+k<b));
  if(c.filter(Boolean).length!==Math.min(b-a,2*k-b+a))throw Error("crossing");
  all.push(c);
 }
 let min=k;
 for(const x of all)for(const y of all){
  let same=0, opposite=0;
  for(let i=0;i<k;i++)if(x[i]&&y[i]){if(x[i]===y[i])same++;else opposite++;}
  min=Math.min(min,Math.max(same,opposite));
 }
 if(min!==Math.ceil((2*r-k)/2))throw Error("small bound");
 console.log(k,r,min);
}
