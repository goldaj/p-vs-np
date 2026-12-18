"use strict";
function pop(x){let c=0;while(x){c++;x&=x-1;}return c;}
function pack(edges,special=[]){return [0,...edges,...special].sort((a,b)=>a-b).slice(1);}
const bit=x=>1<<x, e=(x,y)=>bit(x)|bit(y),full=63;
let all=[],anch=[];
for(let u=0;u<6;u++)for(let v=u+1;v<6;v++){
 let a=e(u,v),b=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)if(pop(e(i,j)&a)===1)b.push(e(i,j));
 let s=pack(b);all.push(s);if(u===0)anch.push(s);
}
for(let c=0;c<6;c++)for(let u=0;u<6;u++)if(u!==c)for(let v=0;v<6;v++)if(v!==c&&v!==u){
 let a=[],higher=[],other=e(u,v);
 for(let j=0;j<6;j++)if(j!==c&&j!==v){a.push(e(c,j));if(j!==u)higher.push(e(c,j)|other);}
 let s=pack([...a,other],higher);all.push(s);if(c===0)anch.push(s);
}
for(let a=1;a<64;a+=2)if(pop(a)===3){
 let b=full^a,aa=[],bb=[];for(let i=0;i<6;i++)((a>>i)&1?aa:bb).push(i);
 for(let c of aa)for(let d of bb){
  let ll=aa.filter(i=>i!==c).map(i=>e(c,i)),rr=bb.filter(i=>i!==d).map(i=>e(d,i));
  let s=pack([...ll,...rr],ll.flatMap(x=>rr.map(y=>x|y)));all.push(s);if(c===0)anch.push(s);
 }
}
if(all.length!==225||anch.length!==55)throw Error("shape");

function label(n,edges,higher=[],disjoint=false){
 let values=[0,...edges.map(([a,b])=>e(a,b)),...higher];
 if(disjoint) {
  const edge=e(n-2,n-1);
  values.push(...values.map(x=>x|edge));
 }
 if(values.length!==10)throw Error("bad shape "+values);
 const forms=new Map;
 function walk(p) {
  if(p.length===n) {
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
let bank=[label(6,d,forced(d)),label(6,t,forced(t)),label(6,k),label(6,h),label(6,[[0,1],[1,2],[2,3]],[15],true),label(6,[[0,1],[1,2],[2,3],[3,0]],[],true)];
let right6=bank.flat(),right7=label(7,[[0,1],[0,2],[0,3],[0,4]],[],true);
if(bank.map(b=>b.length).join()!=="90,60,10,15,180,45"||right7.length!==105)throw Error("wrong bank");
const parity=Array.from({length:128},(_,i)=>pop(i)&1),A=new Float64Array(72);
function top(left,right){for(let i=0;i<8;i++)for(let j=0;j<9;j++)A[i*9+j]=parity[left[i]&right[j]];
 let r=0,prev=1;
 for(let c=0;c<9&&r<8;c++){let i=r;while(i<8&&!A[9*i+c])i++;if(i===8)continue;
  if(i!==r)for(let j=c;j<9;j++){let v=A[9*r+j];A[9*r+j]=A[9*i+j];A[9*i+j]=v;}
  const a=A[r*9+c];
  for(let u=r+1;u<8;u++){let v=A[u*9+c];for(let j=c+1;j<9;j++)A[u*9+j]=(a*A[u*9+j]-v*A[r*9+j])/prev;A[u*9+c]=0;}
  prev=a;r++;
 }
 return Math.abs(prev);
}
const hist={};let orders=0,cases=0;
for(let [n,right] of [[6,right6],[7,right7]])for(let w=1;w<(1<<(n+6));w+=2)if(pop(w)===6){
 orders++;let p=[],gap=0;
 for(let i=0;i<n+6;i++)if((w>>i)&1)p.push((1<<gap)-1);else gap++;
 let phase=Array(64).fill(0);
 for(let i=1;i<64;i++){let b=i&(-i);phase[i]=phase[i^b]^p[Math.log2(b)];}
 for(let ll of anch){let left=ll.map(x=>phase[x]);for(let rr of right){let v=top(left,rr);cases++;hist[v]=(hist[v]??0)+1;}}
}
console.log(JSON.stringify({orders,cases,hist}));
