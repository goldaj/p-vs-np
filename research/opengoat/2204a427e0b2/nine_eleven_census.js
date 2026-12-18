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

function bank(n){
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
const R5=bank(5), R6=bank(6),R7=bank(7);
if([R5[0].length,R6[0].length,R7[0].length].join()!=="493,660,231")throw Error("bank mismatch "+JSON.stringify([R5[1],R6[1],R7[1]]));
const phaseParity=Array.from({length:128},(_,i)=>pop(i)&1),mat=new Float64Array(80);
let checks=0,errors=0;
function fill(left,right){for(let i=0;i<8;i++)for(let j=0;j<10;j++)mat[i*10+j]=phaseParity[left[i]&right[j]];}
function bareiss(left,right){fill(left,right);
 let r=0,prev=1;
 for(let c=0;c<10&&r<8;c++){let i=r;while(i<8&&!mat[10*i+c])i++;if(i===8)continue;
  if(i!==r)for(let j=c;j<10;j++){let v=mat[10*r+j];mat[10*r+j]=mat[10*i+j];mat[10*i+j]=v;}
  const a=mat[r*10+c];
  for(let u=r+1;u<8;u++){let v=mat[u*10+c];for(let j=c+1;j<10;j++)mat[u*10+j]=(a*mat[u*10+j]-v*mat[r*10+j])/prev;mat[u*10+c]=0;}
  prev=a;r++;
 }
 return [r,Math.abs(prev)];
}
function modRank(left,right,q){fill(left,right);let r=0;
 for(let c=0;c<10&&r<8;c++){let i=r;while(i<8&&!mat[10*i+c])i++;if(i===8)continue;
  if(i!==r)for(let j=c;j<10;j++){let v=mat[10*r+j];mat[10*r+j]=mat[10*i+j];mat[10*i+j]=v;}
  let x=1;while(x*mat[10*r+c]%q!==1)x++;
  for(let u=r+1;u<8;u++){const v=mat[10*u+c]*x%q;for(let j=c+1;j<10;j++)mat[10*u+j]=(mat[10*u+j]-v*mat[10*r+j]+q*q)%q;mat[10*u+c]=0;}
  r++;
 }
 return r;
}
const hist={};let orders=[],cases=0;
for(let [n,[right]] of [[5,R5],[6,R6],[7,R7]]){
 let os=0;
 for(let w=1;w<(1<<(n+6));w+=2)if(pop(w)===6){
  let rev=1;for(let i=1;i<n+6;i++)if((w>>i)&1)rev|=1<<(n+6-i);
  if(rev<w)continue;os++;
  let p=[],gap=0;for(let i=0;i<n+6;i++)if((w>>i)&1)p.push((1<<gap)-1);else gap++;
  let phase=Array(64).fill(0);for(let i=1;i<64;i++){let b=i&(-i);phase[i]=phase[i^b]^p[Math.log2(b)];}
  for(let ll of anch){let left=ll.map(x=>phase[x]);for(let rr of right){let [r,v]=bareiss(left,rr);cases++;hist[v]=(hist[v]??0)+1;
   let a=v;while(a&&a%2===0)a/=2;for(let q=3;q<=a;q+=2)if(a%q===0){checks++;if(modRank(left,rr,q)!==r)errors++;while(a%q===0)a/=q;}
  }}
 }
 orders.push(os);
}
console.log(JSON.stringify({orders,cases,hist,checks,errors,left:anch.length,right:[R5[1],R6[1],R7[1]]}));
