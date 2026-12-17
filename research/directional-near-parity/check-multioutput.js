const pop=x=>{let z=0;for(;x;x&=x-1)z++;return z;};
for(let n=1;n<=3;n++){
 const N=1<<n,s=2;let test=0,large=0,low=0,tie=0;
 for(let f=0;f<4**N;f++){
  const out=x=>f>>(2*x)&3;
  let p=[],B=0;
  for(let i=0;i<n;i++){let c=[0,0,0,0];for(let x=0;x<N;x++)if(!(x>>i&1))c[out(x)^out(x|(1<<i))]++;
    p.push(c.indexOf(Math.max(...c)));if(c.filter(k=>k===c[p[i]]).length>1)tie++;
    B+=N/2-c[p[i]];
  }
  let cnt=[0,0,0,0], L=x=>p.reduce((v,k,i)=>v^((x>>i&1)?k:0),0),g=x=>out(x)^L(x);
  let edge=0;for(let x=0;x<N;x++){cnt[g(x)]++;for(let i=0;i<n;i++)if(!(x>>i&1)&&g(x)!==g(x|1<<i))edge++;}
  const best=Math.max(...cnt),k=N-best,H=cnt.reduce((h,c)=>c?h-c/N*Math.log2(c/N):h,0);
  if(edge!==B||k>B||2*B+1e-10<N*H||(B<N/2&&best<=N/2))throw Error([n,f,B,k,H]);
  B<N/2?low++:large++;test++;
 }
 console.log({n,functions:test,low,large,tie});
}
