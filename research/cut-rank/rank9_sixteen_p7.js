// 16 columns of binary rank nine, exactly seven singleton basis labels.
const p=new Uint8Array(65536);for(let i=1;i<p.length;i++)p[i]=p[i>>1]+(i&1);
const S=new Map(), T=[], W=[];
function add(a,b,d,key){
 function signature(a,b){const K=new Uint8Array(16);for(let j=0;j<9;j++)K[8*+(j>=2)+((d>>j&1)<<2)+((b>>j&1)<<1)+(a>>j&1)]++;return [...K].join(',');}
 const s=signature(a,b),t=b?signature(b,a):s; const k=s<t?s:t;
 if(!S.has(k))S.set(k,[a,b,d,key]);
}
for(let x=1;x<512;x++){if(p[x]===2)add(0,0,x,'no_heavy');if(p[x]===3)T.push(x);if(p[x]===4)W.push(x);}
for(const x of T)for(let j=0;j<9;j++)add(x,0,1<<j,'one_triple');
for(const x of W)add(x,0,0,'one_quad');
for(const x of T)for(const y of T)if(x<y&&p[x&y]<=1)add(x,y,0,'two_triples');
const out={}, cache=new Uint16Array(512);
for(const [a,b,D,key] of S.values()){
 const state=out[key]??={profiles:0,graphs:0,maxUpper:0,maxExtraRows:0};state.profiles++;
 const h=[a,b].filter(Boolean), C=[4,8,16,32,64,128,256,...h];
 const d=Array.from({length:9},(_,i)=>(i<2?3:2)-(D>>i&1)-(a>>i&1)-(b>>i&1));
 function count(){
  if(C.length!==16)throw Error('wrong column count');
  state.graphs++;
  const B=Array.from({length:9},(_,i)=>C.reduce((z,c,j)=>z|((c>>i&1)<<j),0));
  let upper=B.reduce((s,row)=>s+p[row],0), extras=0;
  for(let m=1;m<512;m++){const l=m&-m,r=cache[m]=cache[m^l]^B[31-Math.clz32(l)];if(p[m]>1&&p[r]>=2&&p[r]<=3&&B.every(row=>p[row&r]<=1)){upper+=p[r];extras++;}}
  state.maxUpper=Math.max(state.maxUpper,upper);state.maxExtraRows=Math.max(state.maxExtraRows,extras);
 }
 function dfs(){
  const v=d.indexOf(Math.max(...d)),z=d[v];if(z===0){count();return;}
  const J=d.map((n,j)=>n&&j!==v&&!h.some(x=>(x>>v&1)&&(x>>j&1))?j:-1).filter(j=>j>=0);
  d[v]=0;
  function choose(i,k){if(!k){dfs();return;}for(let j=i;j<=J.length-k;j++){const u=J[j];d[u]--;C.push((1<<v)|(1<<u));choose(j+1,k-1);C.pop();d[u]++;}}
  choose(0,z);d[v]=z;
 }
 dfs();
}
console.log(JSON.stringify(out));
