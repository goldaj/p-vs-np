"use strict";
function pop(x){let c=0;while(x){c++;x&=x-1;}return c;}
const bit=x=>1<<x,e=(x,y)=>bit(x)|bit(y);
function label(n,edges,higher=[],disjoint=false,anchor=[]){
 let values=[0,...edges.map(([a,b])=>e(a,b)),...higher];
 if(disjoint) {
  const edge=e(n-2,n-1);
  values.push(...values.map(x=>x|edge));
 }
 if(values.length!==10)throw Error("bad shape "+values);
 const forms=new Map;
 function walk(p) {
  if(p.length===n) {
   if(anchor.length && !anchor.some(i=>p[i]===0))return;
   const a=values.map(x=>{let m=0;for(let i=0;i<n;i++)if((x>>i)&1)m|=bit(p[i]);return m;}).sort((a,b)=>a-b).slice(1);
   forms.set(a.join(","),a); return;
  }
  for(let i=0;i<n;i++)if(!p.includes(i))walk([...p,i]);
 }
 walk([]);return [...forms.values()];
}
function forced(edges){let mm=new Map;edges=edges.map(([u,v])=>e(u,v));for(let i=0;i<edges.length;i++)for(let j=0;j<i;j++)if(!(edges[i]&edges[j])){let m=edges[i]|edges[j];mm.set(m,(mm.get(m)??0)+1);}return [...mm].filter(([,n])=>n===1).map(([m])=>m);}
let d=[[0,1],[0,2],[0,3],[1,4],[1,5]],t=[[0,1],[1,2],[0,2],[0,3],[0,4],[0,5]];
let k=Array.from({length:3},(_,i)=>[3,4,5].map(j=>[i,j])).flat(),h=[[0,1],...[0,1].flatMap(i=>[2,3,4,5].map(j=>[i,j]))];

function bank(n,restricted){
 if(n===7)return label(7,[[0,1],[0,2],[0,3],[0,4]],[],true,restricted?[0]:[]);
 const spec=[[d,forced(d),false,[0,1]],[t,forced(t),false,[0]],[k,[],false,[0,1,2,3,4,5]],
 [h,[],false,[0,1]],[[[0,1],[1,2],[2,3]],[15],true,[4,5]],[[[0,1],[1,2],[2,3],[3,0]],[],true,[4,5]]];
 return spec.flatMap(([edge,m,disjoint,a])=>label(6,edge,m,disjoint,restricted?a:[]));
}
const L6=bank(6,true),L7=bank(7,true),R6=bank(6,false),R7=bank(7,false);
if([L6.length,L7.length,R6.length,R7.length].join()!=="130,15,400,105")throw Error("wrong bank");
function elevenBank(n){
 const es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j,e(i,j)]);
 const lookup=Array.from({length:n},()=>Array(n).fill(0));
 const out=new Map,mCounts={};
 function add(m,chosen){
  const s=chosen.slice().sort((a,b)=>a-b);
  const key=s.join(",");
  if(out.has(key))throw Error("duplicate support");
  out.set(key,s);mCounts[m]=(mCounts[m]??0)+1;
 }
 function test(g) {
  const p=Array.from({length:n},(_,i)=>i),F=x=>p[x]===x?x:F(p[x]);
  const deg=Array(n).fill(0);
  for(const [i,j] of g){p[F(i)]=F(j);deg[i]++;deg[j]++;lookup[i][j]=1;}
  if(new Set(p.map((_,i)=>F(i))).size===1 && !deg.includes(g.length)){
   // The connected degree pattern (4,4,2,2,2,2) with eight edges
   // is ineligible when it is the K2,4 edge pattern: exactly two nonzero
   // four-minors cannot occur on that complete bipartite block.
   const hubs=deg.map((x,i)=>x===4?i:-1).filter(x=>x>=0);
   const blocked=n===6&&g.length===8&&hubs.length===2&&g.every(([i,j])=>hubs.includes(i)!==hubs.includes(j));
   if(!blocked) {
    const f=[1],must=[],option=[];
    for(let m=1;m<(1<<n);m++){
     let i=0;while(!((m>>i)&1))i++;
     const r=m^bit(i);let v=0;
     for(let j=i+1;j<n;j++) if(((r>>j)&1)&&lookup[i][j])v+=f[r^bit(j)];
     f[m]=v;if(v===1)must.push(m);if(v>1)option.push(m);
    }
    const rem=10-must.length;
    if(rem>=0&&rem<=option.length) {
     function choose(a,i,k){if(!k){add(g.length,[...must,...a]);return;}for(let j=i;j<=option.length-k;j++){a.push(option[j]);choose(a,j+1,k-1);a.pop();}}
     choose([],0,rem);
    }
   }
  }
  for(const [i,j] of g)lookup[i][j]=0;
 }
 for(let m=n-1;m<=8;m++){
  function rec(a,i,k){if(!k){test(a);return;}for(let j=i;j<=es.length-k;j++){a.push(es[j]);rec(a,j+1,k-1);a.pop();}}
  rec([],0,m);
 }
 if(n===5)add(10,es.map(a=>a[2]));
 if(n===7)for(let [u,v] of es)add(10,es.filter(([i,j])=>((i===u||i===v)!==(j===u||j===v))).map(a=>a[2]));
 return [[...out.values()],mCounts];
}
const E5=elevenBank(5), E6=elevenBank(6),E7=elevenBank(7);
if([E5[0].length,E6[0].length,E7[0].length].join()!=="493,660,231")throw Error("bank mismatch "+JSON.stringify([E5[1],E6[1],E7[1]]));

const files={L6,L7,R5:E5[0],R6:E6[0],R7:E7[0]};
const fs=require("node:fs");
const path=require("node:path");
const out=process.argv[2]||".";
fs.mkdirSync(out,{recursive:true});
for(const [p,a] of Object.entries(files)) fs.writeFileSync(path.join(out,p+".txt"),a.length+"\n"+a.map(x=>x.join(" ")).join("\n")+"\n");
