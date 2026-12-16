// node check.js ; exact BigInt fixtures, not a proof of the parent fit.
const mul=(a,b)=>a.map(r=>b[0].map((_,i)=>r.reduce((s,x,j)=>s+x*b[j][i],0n)));
const I=[[1n,0n],[0n,1n]], P=[[1n,2n],[0n,1n]], Q=[[1n,0n],[3n,1n]];
const A=[[1n,1n],[0n,1n]], B=[[1n,0n],[-1n,1n]];
const Ai=[[1n,-1n],[0n,1n]], Bi=[[1n,0n],[1n,1n]];
const pow=(M,Mi,k)=>{let O=I;for(let i=0;i<Math.abs(k);i++)O=mul(O,k<0?Mi:M);return O};
const prod=(xs)=>xs.reduce(mul,I);
const x0=[[1n],[2n]],y0=[[3n],[4n]],lt=[[2n,-1n]],rt=[[1n,1n]];
let boundaryCases=0;
for(let k=-8;k<=8;k++){
  const a=pow(A,Ai,k),b=pow(B,Bi,k);
  const full=mul(lt,mul(prod([Q,a,P]),x0))[0][0]*mul(rt,mul(prod([P,b,Q]),y0))[0][0];
  const reduced=mul(mul(lt,Q),mul(a,mul(P,x0)))[0][0]*mul(mul(rt,P),mul(b,mul(Q,y0)))[0][0];
  if(full!==reduced)throw Error("boundary mismatch "+k);
  boundaryCases++;
}
// Rational numerator of 2*2^k-1, with positive denominator.
const numerator=k=>k>=0 ? 2n*(2n**BigInt(k))-1n : 2n-(2n**BigInt(-k));
for(let k=0;k<=25;k++)if(numerator(k)===0n)throw Error("unexpected nonnegative zero");
if(numerator(-1)!==0n)throw Error("negative counterexample failed");
console.log(JSON.stringify({boundaryCases,nonnegativeChecks:26,negativeZero:-1}));
