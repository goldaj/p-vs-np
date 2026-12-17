const universe=Array.from({length:8},(_,m)=>[m>>2&1,2+(m>>1&1),4+(m&1)]);
const tris=[[0,2,4],[1,3,4],[0,3,5]], weight2=[1,0,0,1,1,0];
const sum=t=>t.reduce((s,j)=>s+weight2[j],0);
const e=(i,j)=>tris.some(t=>t.includes(i)&&t.includes(j));
const closure=universe.filter(([a,b,c])=>e(a,b)&&e(a,c)&&e(b,c));
const shares=closure.map((a,i)=>closure.slice(i+1).map(b=>[a,b,a.filter(x=>b.includes(x))])).flat().filter(z=>z[2].length===2);
function* perms(xs){if(!xs.length)yield [];for(let i=0;i<xs.length;i++)for(let tail of perms(xs.filter((_,k)=>k!==i)))yield [xs[i],...tail]}
const count={prefix:0,both:0,orderings:0};
for(const order of perms([0,1,2,3,4,5])){
 const at=order.map((_,j)=>order.indexOf(j));
 const tips=closure.map(t=>Math.max(...t.map(j=>at[j])));
 const prefix=(new Set(tips)).size===tips.length;
 const later=shares.every(([a,b,edge])=>Math.min(...[a,b].map(t=>at[t.find(v=>!edge.includes(v))]))>Math.max(...edge.map(v=>at[v])));
 count.orderings++; count.prefix+=+prefix; count.both+=+(prefix&&later);
}
if(tris.some(t=>sum(t)!==2)||closure.length!==4||!closure.some(t=>sum(t)===3)||count.both!==0||count.prefix===0)throw Error("audit");
console.log(JSON.stringify({closure,count}));
