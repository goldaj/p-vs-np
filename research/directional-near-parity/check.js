// Exhaust exact boundary inequality and majority-parity correction for all functions n<=4.
for(let n=1;n<=4;n++){
  let N=1<<n, max=1<<N, passed=0;
  let par=Array.from({length:N},(_,x)=>x.toString(2).replaceAll('0','').length%2);
  for(let f=0;f<max;f++){
    const bit=x=>f>>x&1;
    let B=0,S=0;
    for(let i=0;i<n;i++){
      let m=1<<i,d=0;
      for(let x=0;x<N;x++)if(!(x&m))d+=bit(x)^bit(x|m);
      B+=Math.min(d,N/2-d);
      if(d>N/4)S|=m;
    }
    const g=x=>bit(x)^par[S&x];
    let b=0,k0=0;
    for(let x=0;x<N;x++){k0+=g(x);for(let i=0;i<n;i++)if(!(x>>i&1))b+=g(x)^g(x|1<<i);}
    const k=Math.min(k0,N-k0);
    if(b!==B||k>B||(k>0&&(1n<<BigInt(n*k))>(BigInt(k)**BigInt(k)<<BigInt(B))))throw Error([n,f,k,B]);
    const c=+(k0>N/2), E=new Set(Array.from({length:N},(_,x)=>x).filter(x=>g(x)!==c));
    if(E.size!==k||Array.from({length:N},(_,x)=>x).some(x=>(par[S&x]^c^+E.has(x))!==bit(x)))throw Error([n,f]);
    passed++;
  }console.log({n,passed});
}