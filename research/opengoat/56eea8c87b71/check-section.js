// Run with Node.js. Checks the explicit section, not global CP lower bounds.
let accepted = 0;
for (let mask = 1; mask < 8; mask++) {
  const u = [0,1,2].map(i => (mask >> i) & 1);
  const e = (1-u[0])*u[1];
  const s = [u[0], e, 1-u[0]-e];
  const A = s.map((x,i) => [s[(i+2)%3],s[(i+1)%3],x]);
  const B = s.map(x => [x,0,1-x]);
  const U = u.map(x => [1-x,x,0]);
  const C = [0,0,1], T=[0,1,0];
  const same = (v,w) => v.some((x,i)=>x && w[i]);
  for (const v of [...A,...B,...U,C,T])
    if (v.reduce((sum,x)=>sum+x,0)!==1 || v.some(x=>x!==0 && x!==1)) throw Error(mask);
  const edges = [[T,C]];
  for(let i=0;i<3;i++) edges.push([A[i],A[(i+1)%3]],[A[i],B[i]],[B[i],U[i]],[B[i],T],[U[i],C]);
  for (const [v,w] of edges) if(same(v,w)) throw Error(mask);
  accepted++;
}
console.log({accepted});
