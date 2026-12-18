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
const parity=Array.from({length:64},(_,i)=>pop(i)&1),A=new Float64Array(64);
function top(left,right){for(let i=0;i<8;i++)for(let j=0;j<8;j++)A[i*8+j]=parity[left[i]&right[j]];
 let r=0,prev=1;
 for(let c=0;c<8;c++){let i=r;while(i<8&&!A[8*i+c])i++;if(i===8)continue;
  if(i!==r)for(let j=c;j<8;j++) {let v=A[8*r+j];A[8*r+j]=A[8*i+j];A[8*i+j]=v;}
  const a=A[r*8+c];
  for(let u=r+1;u<8;u++) {
   let v=A[u*8+c];
   for(let j=c+1;j<8;j++)A[u*8+j]=(a*A[u*8+j]-v*A[r*8+j])/prev;
   A[u*8+c]=0;
  }
  prev=a;r++;
 }
 return Math.abs(prev);
}
const hist={};let orders=0,cases=0;
for(let w=1;w<4096;w+=2)if(pop(w)===6){
 orders++;let p=[],gap=0;
 for(let i=0;i<12;i++)if((w>>i)&1)p.push((1<<gap)-1);else gap++;
 let phase=Array(64).fill(0);
 for(let i=1;i<64;i++){let b=i&(-i);phase[i]=phase[i^b]^p[Math.log2(b)];}
 for(let l of anch){let left=l.map(x=>phase[x]);for(let rr of all){let v=top(left,rr);cases++;hist[v]=(hist[v]??0)+1;}}
}
console.log(JSON.stringify({orders,cases,hist}));
