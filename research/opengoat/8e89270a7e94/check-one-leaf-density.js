const n=6, all=(1<<n)-1,es=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
let total=0,special=0;
for(let g=0;g<(1<<es.length);g++){
 const E=es.filter((_,k)=>g>>k&1),d=Array(n).fill(0),N=Array(n).fill(0);
 for(const [a,b] of E){d[a]++;d[b]++;N[a]|=1<<b;N[b]|=1<<a;}
 const L=d.flatMap((x,i)=>x===1?[i]:[]);
 if(d.includes(0)||L.length!==1)continue;
 total++;
 const z=L[0], hit=[], scores=[];
 for(let a=-1;a<n;a++)for(let b=a+1;b<n;b++){
  const c=a<0?d[b]:d[a]+d[b]-2*(N[a]>>b&1);
  scores.push([a,b,c]);
  if(a>=0&&a!==z&&b!==z&&c===E.length)hit.push(all^((1<<a)|(1<<b)|(1<<z)));
 }
 if(hit.length>1)throw Error('multiple');
 if(hit.length)special++;
 const bad=[];
 for(let U=0;U<=all;U++){
  const remaining=n-U.toString(2).replaceAll('0','').length;
  if(scores.some(([a,b,c])=>{
    const s=+(a>=0&&!(U>>a&1))+(!(U>>b&1)?1:0);
    return c+s<=1 || E.length+remaining-c-s<=1;
  }))bad.push(U);
 }
 const mins=bad.filter(u=>!bad.some(v=>v!==u&&(u&v)===v)).sort((a,b)=>a-b);
 if(mins.join()!=[1<<z,...hit].sort((a,b)=>a-b).join())throw Error('masks');
}
if(total!==9150||special!==120)throw Error('wrong totals');
console.log(JSON.stringify({n,total,special}));
