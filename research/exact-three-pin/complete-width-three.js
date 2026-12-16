function check(n){
const F=(1<<n)-1, cfg=new Map(),pop=x=>x.toString(2).replaceAll('0','').length;
for(let p=1;p<F;p++)for(let q=1;q<F;q++)if(!(p&q)&&pop(p|q)===3&&((p|q)&(F^63))===(F^63)){
 const k=[7,56].map(g=>pop(p&g)+':'+pop(q&g)).sort().join('/')+'/'+pop(p&(F^63))+':'+pop(q&(F^63));if(!cfg.has(k))cfg.set(k,[p,q]);
}
let nodes=0, cap=250000, exhausted=0,limited=0,answers=[];
for(const [p,q] of cfg.values()){
 const S=Array.from({length:F},(_,i)=>i).filter(s=>(s&7)&&(s&56)&&((s&p)||(s&q)!==q));S.sort((a,b)=>pop(a)-pop(b));const msk=S.map((_,i)=>1n<<BigInt(i)),poss=S.map(()=>[]);
 if(S.filter(s=>pop(s)===2).length>n){exhausted++;continue;}
 for(let v=0;v<n;v++)for(let a=0;a<n;a++)if(a!==v)for(let b=a+1;b<n;b++)if(b!==v){const dep=(1<<a)|(1<<b),ix=[];let cov=0n;for(let i=0;i<S.length;i++)if(!(S[i]>>v&1)&&(dep&S[i])===dep){cov|=msk[i];ix.push(i);}for(let i of ix)poss[i].push({v,a,b,cov})}
 const c=[];let loc=0,stop=false;function go(u,m){nodes++;if(++loc>cap){stop=true;return;}if(!u)return c.slice();let best;for(let i=0;i<S.length;i++)if(u&msk[i]){const L=poss[i].filter(e=>!(m>>e.v&1));if(!L.length)return;if(!best||L.length<best.length)best=L;if(best.length===1)break;}for(let e of best){c.push([e.v,e.a,e.b]);let y=go(u&~e.cov,m|1<<e.v);if(y||stop)return y;c.pop()}}
 let y=go((1n<<BigInt(S.length))-1n,0);if(y){for(let i=0;i<n;i++)if(!y.some(e=>e[0]===i)){let rem=[...Array(n).keys()].filter(j=>j!==i);y.push([i,rem[0],rem[1]])};if(S.some(s=>!y.some(([v,a,b])=>!(s>>v&1)&&(s>>a&1)&&(s>>b&1))))throw Error();answers.push({p,q,y})}
 else if(stop)limited++;else exhausted++;
}return {n,cfg:cfg.size,nodes,exhausted,limited,answers};}

function exact(n, extras){
 const F=(1<<n)-1,S=Array.from({length:F},(_,i)=>i).filter(s=>extras.every(([p,q])=>(s&p)||((s&q)!==q)));
 const bits=S.map((_,i)=>1n<<BigInt(i)),rows=S.map(()=>[]);
 for(let v=0;v<n;v++)for(let a=0;a<n;a++)if(a!==v)for(let b=a+1;b<n;b++)if(b!==v){
   const dep=(1<<a)|(1<<b),hits=[];let cover=0n;
   for(let i=0;i<S.length;i++)if(!(S[i]>>v&1)&&(dep&S[i])===dep){cover|=bits[i];hits.push(i);}
   for(const i of hits)rows[i].push([v,cover]);
 }
 let nodes=0;
 function dfs(u,done){nodes++;if(!u)return true;let best;
   for(let i=0;i<S.length;i++)if(u&bits[i]){const a=rows[i].filter(([v])=>!(done>>v&1));if(!a.length)return false;if(!best||a.length<best.length)best=a;}
   return best.some(([v,mask])=>dfs(u&~mask,done|1<<v));
 }
 const exists=dfs((1n<<BigInt(S.length))-1n,0);return {n,nodes,exists};
}
const pure = [[7,[7,11,112]],[7,[7,25,98]],[8,[7,25,224]]].map(([n,x])=>exact(n,x.map(p=>[p,0])));
const overlap=[5,6,7].map(n=>{const ps=new Map(), F=(1<<n)-1;
 for(let a=1;a<n;a++)for(let b=a+1;b<n;b++){const m=(1<<a)|(1<<b);if((m&(F^31))!==(F^31))continue;
  const k=[7,25].map(g=>+(!!(g>>a&1))+ +(!!(g>>b&1))).sort().join("/");if(!ps.has(k))ps.set(k,m);}
 return {n,orbits:ps.size,tests:[...ps.values()].map(m=>exact(n,[[7,0],[25,0],[m,1]]))};});
const disjoint=[6,7,8,9].map(check);
const pass = pure.every(x=>!x.exists)&&overlap.every(c=>c.tests.every(x=>!x.exists))&&disjoint.every(x=>!x.limited&&!x.answers.length);
if(!pass)throw Error('Unexpected outcome or node cap exceeded');
console.log(JSON.stringify({pure,overlap,disjoint,pass},null,2));