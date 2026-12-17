let st=4358763;const rand=n=>(st=(Math.imul(st,1664525)+1013904223)>>>0)%n;
const den=37;
let checks=0,rows=0;
for(let it=0;it<1000;it++){
  const n=6+rand(15),k=1+rand(5),x=Array.from({length:n},()=>rand(den+1)),w=Array.from({length:n},()=>rand(10));
  const y=x.map(a=>Math.min(k*a,den)),pref=[0];
  for(const u of y)pref.push(pref.at(-1)+u);
  const sets=[];
  for(let z=0;z<20;z++){
    const inSet=Array.from({length:n},()=>rand(5)<2);
    const runs=inSet.reduce((tot,on,i)=>tot+(on&&!inSet[i-1]?1:0),0);
    const mass=x.reduce((s,v,i)=>s+(inSet[i]?v:0),0);
    if(runs<=k&&mass>=den){sets.push([inSet,Math.floor(mass/den)]);rows++}
  }
  let best=Infinity;
  for(let r=0;r<den;r++){
    const hit=Array.from({length:n},(_,i)=>Math.floor((pref[i+1]+r)/den)-Math.floor((pref[i]+r)/den));
    const cost=hit.reduce((s,v,i)=>s+v*w[i],0);best=Math.min(best,cost);
    for(const [row,q] of sets){checks++;if(hit.reduce((s,h,i)=>s+(row[i]?h:0),0)<q)throw Error('demand');}
  }
  if(den*best>k*x.reduce((s,v,i)=>s+v*w[i],0))throw Error('cost');
}
console.log({rows,checks});