// Exact radius-three, n=9,width=4,m=20, target occurrence cap 10.
// A [mask,value] pair forbids every x with (x & mask) == value.
const cand=[];
const pop = m => {let n=0; for(;m;m&=m-1n)n++; return n;};
for(let s=1;s<512;s++) if(pop(BigInt(s))===4)
  for(let v=s;v;v=(v-1)&s){
    let c=0n; for(let x=1;x<512;x++) if((x&s)===v)c|=1n<<BigInt(x);
    cand.push({s,v,c});
  }
const seed=[[39,32],[45,8],[51,49],[54,50],[54,54],[172,128],[60,20],
  [71,4],[71,68],[75,74],[77,73],[77,77],[83,1],[83,2],[83,3],
  [120,24],[120,64],[120,96],[408,16],[396,256]];
const A=seed.map(([s,v])=>cand.find(o=>o.s===s&&o.v===v));
const full=(1n<<512n)-2n;
const deg=a=>Array.from({length:9},(_,i)=>a.reduce((k,z)=>k+((z.s>>i)&1),0));
const merged=a=>a.reduce((k,z)=>k|z.c,0n);
if(cand.length!==1890||A.length!==20||merged(A)!==full||Math.max(...deg(A))!==11)
  throw new Error("seed or universe mismatch");
let groups=0,nodes=0,witness=null;
outer: for(let i=0;i<20;i++)for(let j=i+1;j<20;j++)for(let k=j+1;k<20;k++){
  const kept=A.filter((_,idx)=>idx!==i&&idx!==j&&idx!==k), dd=deg(kept);
  if(dd.some(x=>x>10))continue;
  groups++;
  const need=full^merged(kept), valid=cand.filter(z=>!kept.includes(z)&&dd.every((x,i)=>x+((z.s>>i)&1)<=10));
  function dfs(m,d,C,left){
    nodes++;
    if(left===0)return m?null:C;
    if(pop(m)>32*left)return null;
    const first=m&-m;
    for(const z of valid){
      if(C.includes(z)||(first&&!(z.c&first)))continue;
      const e=d.map((x,i)=>x+((z.s>>i)&1));
      if(e.some(x=>x>10))continue;
      const out=dfs(m&~z.c,e,[...C,z],left-1);
      if(out)return out;
    }
    return null;
  }
  const out=dfs(need,dd,[],3);
  if(out){
    const W=[...kept,...out];
    if(merged(W)!==full||Math.max(...deg(W))>10)throw new Error("invalid witness");
    witness=W.map(z=>[z.s,z.v]); break outer;
  }
}
console.log(JSON.stringify({eligibleRemovalTriples:groups,nodes,witness,seedDegrees:deg(A)}));
