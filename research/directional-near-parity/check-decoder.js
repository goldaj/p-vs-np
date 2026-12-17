const pop=x=>{let z=0;for(;x;x&=x-1)z++;return z;};
function rec(n,F){let N=1<<n,w=0,wi=Array(n).fill(0),d=Array(n).fill(0);for(let x=0;x<N;x++){let b=F(x);w+=b;for(let i=0;i<n;i++)if(x>>i&1)wi[i]+=b;else d[i]+=b^F(x|1<<i);}return [w,wi,d];}
function decode(n,kmax,R){
  const [w,wi,d]=R,N=1<<n,M=N/2;let P=0;
  if(d.some(z=>z<0||z>M||!Number.isInteger(z)))return null;
  d.forEach((v,i)=>{if(v>M/2)P|=1<<i});const b=d.map(z=>Math.min(z,M-z));
  for(let c=0;c<2;c++){
    const w0=P?N/2:c*N;
    const w0i=Array.from({length:n},(_,i)=>!P?c*N/2:P===(1<<i)?(c^1)*N/2:N/4);
    for(let k=0;k<=Math.min(kmax,M);k++){
      if(b.some(z=>z>k||((k-z)&1)))continue;
      let pairs=[];for(let j=0;j<k;j++)for(let l=j+1;l<k;l++)pairs.push([j,l]);
      for(let neg=0;neg<1<<k;neg++){
        if(k-2*pop(neg)!==w-w0)continue;
        const want=neg^(c?((1<<k)-1):0);
        const cols=wi.map((v,i)=>Array.from({length:1<<k},(_,x)=>x).filter(x=>pop(x)-2*pop(x&neg)===v-w0i[i]));
        if(cols.some(C=>!C.length))continue;
        for(let ei=0;ei<1<<pairs.length;ei++){
          let states=new Map([["0|"+'0'.repeat(pairs.length),{ds:Array(pairs.length).fill(0),s:0,p:[]}]]);
          for(let i=0;i<n&&states.size;i++){
            const newer=new Map(), E=cols[i].map(x=>[x,pairs.map(([j,l])=>(x>>j^x>>l)&1)]).filter(([x,ds])=>ds.reduce((r,d,e)=>r+((ei>>e&1)?d:0),0)===(k-b[i])/2);
            for(const z of states.values())for(const [x,ds] of E){
              const d=z.ds.map((a,j)=>Math.min(2,a+ds[j]));
              if(d.some((a,j)=>ei>>j&1 && a===2))continue;
              const s=z.s^(P>>i&1?x:0);
              newer.set(s+"|"+d.join(''),{ds:d,s,p:[...z.p,x]});
            }
            states=newer;
          }
          for(const z of states.values())if(z.s===want&&z.ds.every((u,j)=>u===((ei>>j&1)?1:2))){
            const E=new Set(Array.from({length:k},(_,j)=>z.p.reduce((v,col,i)=>v|((col>>j&1)<<i),0)));
            return {P,c,E};
          }
        }
      }
    }
  }
  return null;
}
for(let n=1;n<=3;n++){
 let N=1<<n,max=1<<N,K=Math.min(3,N/2);
 let oracle=new Map(), trials=new Map();
 for(let mask=0;mask<max;mask++){
   let f=x=>mask>>x&1, R=rec(n,f),d=R[2],P=0;
   d.forEach((v,i)=>{if(v>N/4)P|=1<<i});
   let t=Array.from({length:N},(_,x)=>(pop(x&P)&1)^f(x)).reduce((a,b)=>a+b,0);
   let k=Math.min(t,N-t),key=JSON.stringify(R);
   oracle.set(key,Math.min(oracle.get(key)??Infinity,k));trials.set(key,R);
   for(let j=0;j<n;j++){let tweak=JSON.parse(key);tweak[1][j]++;trials.set(JSON.stringify(tweak),tweak);}
 }
 let yes=0;
 for(const [key,R] of trials){
   let ans=decode(n,K,R);
   if(!!ans!==((oracle.get(key)??Infinity)<=K))throw Error(key);
   if(ans){yes++;const got=rec(n,x=>ans.c^(pop(x&ans.P)&1)^+ans.E.has(x));if(JSON.stringify(got)!==key)throw Error(key);}
 }
 console.log({n,K,trials:trials.size,recovered:yes});
}
