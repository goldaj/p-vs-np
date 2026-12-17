for (let n=4;n<=7;n++) {
 const pairs=[]; for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)pairs.push([a,b]);
 const all=(1<<n)-1; let graphs=0,isolatedEdges=0;
 for(let g=0;g<(1<<pairs.length);g++){
  const d=Array(n).fill(0),N=Array(n).fill(0);let m=0,L=0;
  for(let k=0;k<pairs.length;k++)if(g>>k&1){const [a,b]=pairs[k];d[a]++;d[b]++;N[a]|=1<<b;N[b]|=1<<a;m++;}
  if(m<4||d.includes(0))continue;
  const leaves=d.flatMap((v,i)=>v===1?[i]:[]);
  if(leaves.length<2)continue;
  for(const z of leaves)L|=1<<z;
  function fiber(U){
   const f=[];
   const nt=n-U.toString(2).replaceAll('0','').length;
   for(let a=-1;a<n;a++)for(let b=a+1;b<n;b++){
    const c=a<0?d[b]:d[a]+d[b]-2*(N[a]>>b&1);
    const s=(a>=0&&!(U>>a&1)?1:0)+(!(U>>b&1)?1:0);
    if(c+s<=1)f.push(a+':'+b+':0');
    if(m+nt-c-s<=1)f.push(a+':'+b+':1');
   }
   return f;
  }
  if(fiber(all^L).length)throw Error('retained leaves allow a witness');
  let isolated=false;
  for(const z of leaves){
   const w=31-Math.clz32(N[z]),out=fiber(1<<z).sort();
   const want=['-1:'+z+':0'];
   if(d[w]===1){isolated=true;want.push(Math.min(z,w)+':'+Math.max(z,w)+':0');}
   if(out.join()!==want.sort().join())throw Error('unexpected singleton fiber');
  }
  graphs++;if(isolated)isolatedEdges++;
 }
 console.log(JSON.stringify({n,graphs,isolatedEdges}));
}