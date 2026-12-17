function witness(n,seed) {
 let x=seed;
 function pick(){x=(Math.imul(x,1664525)+1013904223)|0;return (x>>>0)%n;}
 const w=Math.floor(n*0.0048), degree=new Uint32Array(n), proj=[];
 for(let i=0;i<5*n;i++){
   let a=pick(),b=pick(),c=pick();while(b===a)b=pick();while(c===a||c===b)c=pick();
   const wCount=+(a<w)+ +(b<w)+ +(c<w);
   if(wCount!==1)continue;
   const [u,v]=[a,b,c].filter(y=>y>=w);degree[u]++;degree[v]++;proj.push([u,v]);
 }
 const s=w+degree.filter(d=>d>=2).length;
 const count=proj.filter(([u,v])=>degree[u]>=2||degree[v]>=2).length;
 return {s,count,valid:s/n<=.015&&count>=7*s/6};
}
function unionExponentPerVertex(x){
 const a=7/30,p=x*x*(3-2*x);
 return -Math.log(x)-(1-x)/x*Math.log1p(-x)
    -5*(a*Math.log(a*x/p)+(1/x-a)*(Math.log1p(-a*x)-Math.log1p(-p)));
}
let lo=1e-14,hi=1e-13;
for(let i=0;i<80;i++){const m=(lo+hi)/2;if(unionExponentPerVertex(m)<0)lo=m;else hi=m;}
let runs=[];
for(let seed=1;seed<=12;seed++)runs.push(witness(200000,seed*872347));
console.log(JSON.stringify({lo,hi,runs}));