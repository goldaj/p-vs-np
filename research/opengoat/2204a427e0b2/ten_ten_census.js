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
const parity=Array.from({length:128},(_,i)=>pop(i)&1),A=new Float64Array(81);
function fill(left,right){for(let i=0;i<9;i++)for(let j=0;j<9;j++)A[i*9+j]=parity[left[i]&right[j]];}
function bareiss(left,right){fill(left,right);
 let r=0,prev=1;
 for(let c=0;c<9;c++){let i=r;while(i<9&&!A[9*i+c])i++;if(i===9)continue;
  if(i!==r)for(let j=c;j<9;j++){let v=A[9*r+j];A[9*r+j]=A[9*i+j];A[9*i+j]=v;}
  const a=A[r*9+c];
  for(let u=r+1;u<9;u++){let v=A[u*9+c];for(let j=c+1;j<9;j++)A[u*9+j]=(a*A[u*9+j]-v*A[r*9+j])/prev;A[u*9+c]=0;}
  prev=a;r++;
 }
 return [r,Math.abs(prev)];
}
function modRank(left,right,q){fill(left,right);let r=0;
 for(let c=0;c<9;c++){let i=r;while(i<9&&!A[9*i+c])i++;if(i===9)continue;
  if(i!==r)for(let j=c;j<9;j++){let v=A[9*r+j];A[9*r+j]=A[9*i+j];A[9*i+j]=v;}
  let x=1;while(x*A[9*r+c]%q!==1)x++;
  for(let u=r+1;u<9;u++){const v=A[9*u+c]*x%q;for(let j=c+1;j<9;j++)A[u*9+j]=(A[u*9+j]-v*A[r*9+j]+q*q)%q;A[u*9+c]=0;}
  r++;
 }
 return r;
}
let hist={},checks=0,errors=0,full=[],ordersLog=[],cases=0;
for(let [n,m,leftBank,rightBank] of [[6,6,L6,R6],[7,6,L7,R6],[7,7,L7,R7]]){
 let complete=0,orders=0;
 for(let w=1;w<(1<<(n+m));w+=2)if(pop(w)===n){
  let rev=1;for(let i=1;i<n+m;i++)if((w>>i)&1)rev|=1<<(n+m-i);
  if(rev<w)continue;orders++;
  let p=[],gap=0;for(let i=0;i<n+m;i++)if((w>>i)&1)p.push((1<<gap)-1);else gap++;
  let phase=Array(1<<n).fill(0);
  for(let i=1;i<phase.length;i++){let b=i&(-i);phase[i]=phase[i^b]^p[Math.log2(b)];}
  for(let ll of leftBank){let left=ll.map(x=>phase[x]);for(let rr of rightBank){
   const [r,v]=bareiss(left,rr);cases++;if(r===9)complete++;hist[v]=(hist[v]??0)+1;
   let a=v;while(a&&a%2===0)a/=2;
   for(let q=3;q<=a;q+=2)if(a%q===0){checks++;if(modRank(left,rr,q)!==r)errors++;while(a%q===0)a/=q;}
  }}
 }
 full.push(complete);ordersLog.push(orders);
}
console.log(JSON.stringify({ordersLog,cases,hist,full,checks,errors}));
