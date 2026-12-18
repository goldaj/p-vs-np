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

const fs=require("node:fs");
function write(fn,a){fs.writeFileSync(fn,a.length+"\n"+a.map(x=>x.join(" ")).join("\n")+"\n");}
write("L6.txt",anch);
const E=(a)=>a.map(([i,j])=>e(i,j));
const low={
  2:[[2,[0,e(0,1)]]],
  3:[[3,[0,...E([[0,1],[0,2]])]]],
  4:[[4,[0,...E([[0,1],[0,2],[0,3]])]],[3,[0,...E([[0,1],[1,2],[0,2]])]]],
  6:[[6,[0,...E([[0,1],[0,2],[0,3],[0,4],[0,5]])]],
     [4,[0,...E([[0,1],[0,2],[0,3],[1,2],[1,3]])]],
     [4,[0,...E([[0,1],[1,2],[2,3],[0,3]]),15]],
     [4,[0,...E([[0,1],[1,2],[0,2],[0,3]]),15]]]
};
const banks=new Map;
for(const fsiz of [[2,6],[3,4],[2,2,3]]){
 function emit(parts,k,sz,mask){
  if(k<fsiz.length){for(const [n,a] of low[fsiz[k]])emit([...parts,[n,a]],k+1,sz+n,mask);return;}
  const sets=banks.get(sz)||new Map;
  function walk(p,bm){
   if(p.length===sz){
    let out=[0],idx=0;
    for(const [n,a] of parts){
     const u=a.map(v=>{let h=0;for(let i=0;i<n;i++)if(v>>i&1)h|=bit(p[idx+i]);return h;});
     out=out.flatMap(x=>u.map(y=>x|y));idx+=n;
    }
    out.sort((x,y)=>x-y);if(out.length!==12||new Set(out).size!==12)throw Error("wrong size");
    sets.set(out.join(","),out.slice(1));return;
   }
   for(let i=0;i<sz;i++)if(!(bm>>i&1))walk([...p,i],bm|bit(i));
  }
  walk([],0);banks.set(sz,sets);
 }
 emit([],0,0,0);
}
for(const [n,s] of banks)write("R"+n+".txt",[...s.values()]);
console.log([...banks].map(([n,s])=>[n,s.size]));
