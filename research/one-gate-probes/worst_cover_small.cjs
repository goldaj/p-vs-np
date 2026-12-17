function census(n){
const N=1<<n, gates=[()=>0,()=>1];
for(let i=0;i<n;i++){
 gates.push(x=>(x>>i)&1,x=>Number(!(x>>i&1)));
 for(let j=i+1;j<n;j++)gates.push(x=>((x>>i)&(x>>j))&1,x=>((x>>i)|(x>>j))&1);
}
const rows=Array.from({length:N},(_,i)=>i), all=(1<<N)-1;
const f=gates.map(g=>rows.reduce((s,i)=>s|g(i)<<i,0)), ans=Array.from({length:5},()=>[-1,-1,0,0]);
for(let m=0;m<=all;m++){
 const avail=rows.filter(i=>m>>i&1), cache=new Map();
 function leaf(F){
  const key=F.join(',');if(cache.has(key))return cache.get(key);
  if(!F.length)return 0;
  const supports=new Map();
  for(let w of F){
   let a=w&m,b=w&~m;if(!supports.has(b))supports.set(b, new Set());
   supports.get(b).add(a);
  }
  const want=new Set(F.map(w=>w&m)), sets=[...supports.values()];
  function feasible(i,chosen,budget){
   if(chosen.size===want.size)return true;
   if(!budget||i===sets.length)return false;
   return feasible(i+1,new Set([...chosen,...sets[i]]),budget-1)||feasible(i+1,chosen,budget);
  }
  let k=1;while(!feasible(0,new Set(),k))k++;
  cache.set(key,k);return k;
 }
 function adaptive(F,q){
  if(!q||!F.length)return leaf(F);
  let u=leaf(F);
  for(let i of avail){let a=F.filter(w=>!(w>>i&1)),b=F.filter(w=>w>>i&1);
   if(a.length&&b.length)u=Math.min(u,Math.max(adaptive(a,q-1),adaptive(b,q-1)));}
  return u;
 }
 function fixed(q,reveal=0,s=0){
  if(!q){
   let leaves=new Map();
   for(let w of f){let k=w&reveal;if(!leaves.has(k))leaves.set(k,[]);leaves.get(k).push(w);}
   return Math.max(...[...leaves.values()].map(leaf));
  }
  let z=Infinity;
  for(let i=s;i+q<=avail.length;i++)z=Math.min(z,fixed(q-1,reveal|1<<avail[i],i+1));
  return z;
 }
 for(let q=0;q<5;q++){let k=Math.min(q,avail.length),a=adaptive(f,k),b=fixed(k);
  if(a>ans[q][0]){ans[q][0]=a;ans[q][2]=m}
  if(b>ans[q][1]){ans[q][1]=b;ans[q][3]=m}
 }
}
return ans;
}

for (const n of [2,3]) console.log(JSON.stringify({n,frontier:census(n)}));
