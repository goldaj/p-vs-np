function moves(p){let out=[],n=p.length;
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<=n;c++)out.push([...p.slice(0,a),...p.slice(b,c),...p.slice(a,b),...p.slice(c)]);
return out;}
function stats(p){let n=p.length+1,L=[0,...p],f=new Array(n),seen=new Set();for(let j=0;j<n;j++)f[L[j]]=(L[(j+1)%n]+n-1)%n;
let odd=0,b=0;
for(let a=0;a<n;a++)if(!seen.has(a)){let z=a,v=0;do {seen.add(z);z=f[z];v++;}while(z!==a);odd+=v%2;b+=v>1?v:0;}
return [(n-odd)/2,Math.ceil(b/3),odd];}
let table=[];
for(let n=2;n<=7;n++){
 let orig=Array.from({length:n},(_,i)=>i+1),map=new Map([[orig.join(","),0]]),queue=[orig],tight=0,strong=0,w=null;
 let edges=0;for(let i=0;i<queue.length;i++){let p=queue[i],d=map.get(p.join(","));let [lower,bc,odd]=stats(p);if(lower>d||lower<bc)throw Error("bad bound");tight+=lower===d;if(lower>bc){strong++;if(!w)w={p,d,lower,bc};}
 for(let r of moves(p)){let k=r.join(",");if(Math.abs(stats(r)[2]-odd)>2)throw Error("bad transition");edges++;if(!map.has(k)){map.set(k,d+1);queue.push(r);}}
 }
 table.push({n,size:queue.length,edges,tight,strong,w});
}
console.log(JSON.stringify(table,null,2));