const k=3,N=10,V=1<<N,Y=(1<<(2*k))-1;
let state=28319; const next=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state;};
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
const quad=(dim)=>{const a=[];for(let i=0;i<dim;i++)for(let j=i+1;j<dim;j++)if(next()>>>31)a.push((1<<i)|(1<<j));return a;};
const ev=(poly,x)=>poly.reduce((b,m)=>b^Number((m&x)===m),0);
const tbl=(poly,N)=>Uint8Array.from({length:1<<N},(_,i)=>ev(poly,i));
function anf(f,N){const a=f.slice();for(let j=0;j<N;j++)for(let i=0;i<a.length;i++)if(i>>j&1)a[i]^=a[i^(1<<j)];return a;}
function degree(f,N){const a=anf(f,N);let d=-1;for(let i=0;i<a.length;i++)if(a[i])d=Math.max(d,pop(i));return d;}
function slack(t,N){let s=0;for(let m=1;m<(1<<t.length);m++){const f=Uint8Array.from({length:1<<N},(_,x)=>{let b=1;for(let i=0;i<t.length;i++)if(m>>i&1)b&=t[i][x]^1;return b;});s=Math.max(s,degree(f,N)-pop(m));}return s;}
function run(){
 let checked=0,passed=0,affineResidual=0,slackTwo=0,sMin=0;
 for(let tries=0;tries<40000&&checked<64;tries++){
  const polys=[quad(7),quad(7),quad(7)];
  const p=anf(Uint8Array.from({length:128},(_,x)=>polys.reduce((a,f)=>a&ev(f,x),1)),7);
  const top=Array.from(p.keys()).filter(i=>p[i]&&pop(i)===6);
  if(top.length!==1||top[0]!==Y)continue;
  const rest=checked%4===0?[quad(6),quad(6)]:checked%4===1?[[65,129,66],[66]]:checked%4===2?[[192],[768]]:[quad(N),quad(N)];
  // Affine terms are allowed in every removed output.
  const table=polys.map(q=>tbl(q.concat([1<<(next()%N)]),N)).concat(rest.map(q=>tbl(q,N)));
  const s=slack(table,N);if(s<k)throw Error('global wedge lower bound');
  if(s===k)sMin++;
  for(let y=0;y<=Y;y++){
    const t=table.slice(k).map(a=>Uint8Array.from({length:16},(_,x)=>a[y|(x<<6)]));
    const sp=slack(t,4);if(sp===0)affineResidual++;if(sp===2)slackTwo++;
    if(sp>s-k)throw Error('bound violated');
    passed++;
  }checked++;
 }
 return {checked,passed,affineResidual,slackTwo,sMin};
}
console.log(run());
