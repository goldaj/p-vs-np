'use strict';
const one=[0xAAAA,0xCCCC,0xF0F0,0xFF00];
const bits=new Uint8Array(65536);
for(let x=1;x<bits.length;x++)bits[x]=bits[x>>1]+(x&1);
const S=[0,65535,0,0,0,0,0,0,0];
const L=[], sched=[];
function generate(){
 if(L.length===7){ if(L.includes(3))sched.push(L.slice()); return; }
 for(let x=0;x<4;x++){
  if(x===3 && L.includes(3))continue;
  if(x<3 && L.filter(y=>y===x).length===2)continue;
  if(x<3 && x>0 && !L.includes(x-1))continue;
  L.push(x);generate();L.pop();
 }
}
generate();
const start=Date.now();
let lo=560,hi=0,steps=0,checked=0,best=[];
for(const labels of sched) {
 const seen=new Uint8Array(65536);
 let hit=0;
 function rec(i,n){
  if(i<0||hit===560)return;
  steps++;
  const hi=one[labels[i]],lo=65535^hi;
  for(let a=0;a<n;a++)for(let b=0;b<n;b++){
   const k=(lo&S[a])|(hi&S[b]);
   if(bits[k]===3&&!seen[k]) {seen[k]=1;hit++;}
   if(i===0)continue; let fresh=true; for(let h=0;h<n;h++) if(S[h]===k){fresh=false;break;} if(!fresh)continue;
   S[n]=k;rec(i-1,n+1);
  }
  // An unused slot may implement a duplicate; keep the remainder unchanged.
  if(i>0)rec(i-1,n);
 }
 rec(6,2); checked++;
 if(hit>hi){hi=hit;best=labels;}
 if(hit<lo)lo=hit;
 if(hit===560){console.log('universal',labels);break;}
 if(Date.now()-start>65000){console.log('budget',checked,hi);break;}
}
console.log(JSON.stringify({labels:sched.length,checked,lo,hi,best,steps,ms:Date.now()-start}));


