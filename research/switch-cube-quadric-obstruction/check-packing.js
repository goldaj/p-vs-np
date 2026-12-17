// Node.js; F9 = F3[i]/(i^2-2), integer a+3*b encoding.
const add=(x,y)=>(x%3+y%3)%3+3*((x/3|0)+(y/3|0))%9;
const mul=(x,y)=>((x%3)*(y%3)+2*(x/3|0)*(y/3|0))%3+3*(((x%3)*(y/3|0)+(y%3)*(x/3|0))%3);
const good=(x,y,z)=>{let t=add(add(x,y),z);return add(mul(t,t),mul(2,mul(y,z)))===4;};
const points=[];for(let a=1;a<9;a++)if(a<add(a,a))for(let b=1;b<9;b++)for(let c=1;c<9;c++)points.push([a,b,c]);
const support=([w,v,u])=>points.flatMap(([x,y,z],i)=>good(mul(x,w),mul(y,v),mul(z,u))?[i]:[]);
const candidates=points.map(support);
const listed=[[1,1,1],[3,2,1],[3,1,2],[1,2,2],[1,4,4],[3,8,4],[3,4,8],[1,8,8],[4,5,3],[5,7,3],[5,5,6],[4,7,6]];
const covered=new Set(listed.flatMap(support));
const first=new Set(candidates[0]), intersections={};
for(const cand of candidates.slice(1)){const n=cand.filter(i=>first.has(i)).length;intersections[n]=(intersections[n]||0)+1;}
if(!points.every(([x,y,z])=>good(x,y,z)===good(add(x,x),add(y,y),add(z,z))))throw new Error('quotient');
if(Array.from({length:8},(_,i)=>mul(i+1,i+1)).includes(4))throw new Error('not nonsquare');
if(!candidates.every(s=>s.length===36)||new Set(candidates.map(x=>x.join(','))).size!==256||covered.size!==256)throw new Error('cover');
console.log(JSON.stringify({quotientPoints:points.length, supports:candidates.length, supportSize:candidates[0].length, listed:listed.length, covered:covered.size, intersections}));

function pack(pts,subset){
  const first=new Set(subset[0]);
  const neighbours=subset.flatMap((s,i)=>i>0&&!s.some(x=>first.has(x))?[i]:[]);
  const ss=subset.map(s=>new Set(s));let best=[],nodes=0;
  let dfs=(cl,left)=>{
    nodes++;
    if(cl.length>best.length)best=cl;
    if(cl.length+left.length<=best.length)return;
    for(let i=0;i<left.length;i++){
      const n=left[i];dfs([...cl,n],left.slice(i+1).filter(j=>!subset[n].some(x=>ss[j].has(x))));
    }
  };
  dfs([],neighbours);
  return {neighbours:neighbours.length,max:1+best.length,nodes,witness:[0,...best].map(x=>pts[x])};
}
console.log(JSON.stringify({q:9,...pack(points,candidates)}));
for(const q of [3,5,7,11,13,17]){
   const sq=new Set(Array.from({length:q-1},(_,i)=>(i+1)**2%q));let a=2;while(sq.has(a))a++;
   let pts=[];for(let x=1;x<=(q-1)/2;x++)for(let y=1;y<q;y++)for(let z=1;z<q;z++)pts.push([x,y,z]);
   const sub=pts.map(([u,v,w])=>pts.flatMap(([x,y,z],i)=>{
     x=x*u%q;y=y*v%q;z=z*w%q;
     return ((x+y+z)**2-4*y*z-a)%q===0?[i]:[];
   }));
   const output=pack(pts,sub);
   if(output.max!==(q-1)/2)throw new Error(q);
   console.log(JSON.stringify({q,...output}));
}
