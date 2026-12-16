const range=n=>Array.from({length:n},(_,i)=>i);
const masks=n=>range(1<<n).map(m=>range(n).filter(i=>(m>>i)&1));
function solve(N,clauses){
 const g=range(2*N).map(()=>[]), gt=range(2*N).map(()=>[]);
 for(const [a,b] of clauses) for(const [u,v] of [[a^1,b],[b^1,a]]){g[u].push(v);gt[v].push(u);}
 const seen=new Set(), ends=[], cc=range(2*N).map(()=>-1);
 function dfs(u){if(seen.has(u))return;seen.add(u);g[u].forEach(dfs);ends.push(u);}
 range(2*N).forEach(dfs);
 function fill(u,k){if(cc[u]>=0)return;cc[u]=k;gt[u].forEach(v=>fill(v,k));}
 ends.reverse().forEach((u,k)=>fill(u,k));
 if(range(N).some(x=>cc[2*x]===cc[2*x+1]))return null;
 return range(N).map(x=>cc[2*x]>cc[2*x+1]);
}
function audit(){
 let cases=0, yes=0;
 for(let pat=0;pat<16;pat++){
  const z=(i,j)=>Boolean((pat>>(2*i+j))&1);
  const close=R=>[R,range(2).filter(j=>R.every(i=>z(i,j)))];
  const B=masks(2).map(close), vars=(s,t)=>2*(4*s+t);
  const prefix=[[]];
  for(let n=1;n<=4;n++)for(const p of prefix.filter(p=>p.length===n-1))for(const b of B)prefix.push([...p,b]);
  const valid=D=>range(2).every(i=>range(2).every(j=>!z(i,j)||D.some(([R,C])=>R.includes(i)&&C.includes(j))))&&[0,1,2,3].every(t=>D.filter(d=>d[t>>1].includes(t%2)).length>=3);
  for(const p of prefix){
   ++cases;
   const clauses=[];let impossible=false;
   for(let i=0;i<2;i++) for(let j=0;j<2;j++){
    if(!z(i,j)){for(let s=0;s<2;s++)clauses.push([vars(s,i)^1,vars(s,2+j)^1]);}
    else if(!p.some(([R,C])=>R.includes(i)&&C.includes(j)))for(let a of [i,2+j])for(let b of [i,2+j]) clauses.push([vars(0,a),vars(1,b)]);
   }
   for(let t=0;t<4;t++){
    const d=3-p.filter(b=>b[t>>1].includes(t%2)).length;
    if(d>2)impossible=true;
    if(d===2)for(let s of [0,1])clauses.push([vars(s,t),vars(s,t)]);
    if(d===1)clauses.push([vars(0,t),vars(1,t)]);
   }
   const a=impossible?null:solve(8,clauses);
   const ex=B.some(b=>B.some(c=>valid([...p,b,c])));
   if(Boolean(a)!==ex)throw new Error('decision mismatch');
   if(a){yes++;const D=[...p,...[0,1].map(s=>close(range(2).filter(i=>a[4*s+i])))];if(!valid(D))throw new Error('bad witness');}
  }
 }
 return {cases,yes};
}
console.log(audit());
