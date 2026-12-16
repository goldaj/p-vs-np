// Run with Node.js. Vertices 0-2 and 3-5 are the two disjoint positive triples.
const n=6,N=1<<n,t=[0], edges=Array(n).fill(0);
let orientations=0,solutions=0,first={};
for(let i=0;i<n;++i)t[i]=1<<i;
function survives(S) {
  for(let i=0;i<n;++i) if((S&t[i])&&!(S&edges[i])) return false;
  return true;
}
function choose(v){
  if(v===n){
    ++orientations;
    for(let S=1;S<N;++S) if((S&7)!==7&&(S&56)!==56&&survives(S)){
      const k=S.toString(2).replaceAll('0','').length;
      first[k]=(first[k]||0)+1; return;
    }
    ++solutions; return;
  }
  for(let u=0;u<n;++u) for(let w=u+1;w<n;++w)
    if(u!==v&&w!==v&&!(edges[u]&t[v])&&!(edges[w]&t[v])) {
      edges[v]=t[u]|t[w]; choose(v+1); edges[v]=0;
    }
}
choose(0);
console.log(JSON.stringify({orientations,solutions,first}));
if(solutions)process.exit(1);