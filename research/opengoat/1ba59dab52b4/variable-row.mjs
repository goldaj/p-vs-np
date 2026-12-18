const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
function pc(i){i=i-((i>>>1)&0x55555555);i=(i&0x33333333)+((i>>>2)&0x33333333);return (((i+(i>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
const mask=(1<<30)-1;

const Z=M.map(m=>mask&~m);
const C=Array.from({length:30},(_,j)=>Z.reduce((b,z,i)=>i>0?b|(((z>>j)&1)<<i):b,0));
const cids=m=>Array.from({length:30},(_,i)=>i).filter(i=>m>>i&1);
let cases=0,dist={};
for(let a=1;a<25;a++)for(let b=a+1;b<25;b++)for(let c=b+1;c<25;c++){
 const base=Z[a]&Z[b]&Z[c];if(pc(base)!==15)continue;
 for(const p of [a,b,c]){
  const list=cids(Z[p]&~base),smin={3:100,4:100};if(list.length!==9)throw Error();
  for(let s=1;s<511;s++){
   const k=pc(s);if(k!==3&&k!==4)continue;let X=((1<<25)-2),Y=X;
   for(let i=0;i<9;i++)if(s>>i&1)X&=C[list[i]];else Y&=C[list[i]];
   const z=90-k*Math.min(pc(X),Math.floor(45/k))-(9-k)*Math.min(pc(Y),Math.floor(45/(9-k)));
   smin[k]=Math.min(smin[k],z);
  }
  const key=smin[3]+"/"+smin[4];dist[key]=(dist[key]??0)+1;cases++;
 }
}
console.log(JSON.stringify({cases,dist},null,2));
