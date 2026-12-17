import assert from "node:assert/strict";
const cases=[
 {n:8,limit:20,cost:22,seeds:[[51,0],[85,0],[1,14],[9,20]]},
 {n:10,limit:null,cost:25,seeds:[[99,0],[1,522],[3,72]]},
 {n:12,limit:27,cost:30,seeds:[[325,0],[1,22],[17,72]]},
];
for(const {n,limit,cost,seeds} of cases){
 const N=1<<n,M=N-1,rot=x=>((x<<1)&M)|(x>>(n-1));
 const pop=x=>x.toString(2).replaceAll("0","").length;
 function orbit(r,z){const a=[];for(let u=r,v=z;;){a.push([u,v]);u=rot(u);v=rot(v);if(u===r&&v===z)return a;}}
 function canon(x){for(let u=rot(x);u!==x;u=rot(u))if(u<x)return false;return true;}
 const words=Array.from({length:N-1},(_,x)=>x+1).filter(canon), C=[];
 for(let m=1;m<N;m++)if(pop(m)===4)for(let r=m;r>0;r=(r-1)&m){
  const z=m^r,o=orbit(r,z);if(r*N+z!==Math.min(...o.map(([u,v])=>u*N+v)))continue;
  let c=0n;for(let j=0;j<words.length;j++)if(o.some(([r,z])=>(words[j]&r)===r&&!(words[j]&z)))c|=1n<<BigInt(j);
  C.push({c,w:o.length});
 }
 let visits=0;
 if(limit!==null){
  const by=words.map((_,i)=>C.filter(a=>!!(a.c&(1n<<BigInt(i))))),memo=new Map();
  function dfs(mask,rem){
   visits++;if(!mask)return true;
   if((memo.get(mask)??-1)>=rem)return false;memo.set(mask,rem);
   let opts=null;const str=mask.toString(2);
   for(let i=str.length-1;i>=0;i--)if(str[str.length-1-i]==="1"){
    const b=by[i].filter(j=>j.w<=rem);if(!b.length)return false;
    if(opts===null||b.length<opts.length)opts=b;
   }
   return opts.some(j=>dfs(mask&~j.c,rem-j.w));
  }
  assert.equal(dfs((1n<<BigInt(words.length))-1n,limit),false);
 }
 const w=seeds.flatMap(([r,z])=>orbit(r,z));
 assert.equal(w.length,cost);
 assert.equal(new Set(w.map(p=>p.join(":"))).size,cost);
 assert(w.every(([r,z])=>r>0&&!(r&z)&&pop(r|z)===4));
 const miss=Array.from({length:N},(_,i)=>i).filter(i=>!w.some(([r,z])=>(i&r)===r&&!(i&z)));
 assert.deepEqual(miss,[0]);console.log({n,words:words.length,orbits:C.length,limit,visits,cost});
}
