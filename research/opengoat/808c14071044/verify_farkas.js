"use strict";
const fs=require("fs");
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022848,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const ALL=(1<<30)-1;
const allowed=(i,j)=>(M[i]>>j&1)===0;
const bit=(x,j)=>(x>>j&1)===1;
const choose=(n,max)=>Array.from({length:max},(_,i)=>i).filter(i=>bit(n,i));
const format=x=>{if(!Number.isSafeInteger(x)||x<=0)throw Error("positive exact integer required");return x;};
const closure=(r)=>{
 if(format(r)>=(1<<25)) throw Error("row bound");
 let c=ALL;
 for(let i=0;i<25;i++)if(bit(r,i))c&=ALL^M[i];
 if(!c)throw Error("empty columns");
 let rt=0;
 for(let i=0;i<25;i++)if(!(c&M[i]))rt|=1<<i;
 if(rt!==r)throw Error("rows not closed");
 return c;
};
const source=JSON.parse(fs.readFileSync(process.argv[2]??"FARKAS.json","utf8")), K=source.opening_weights,J=source.competitor_weights;
const fixed=[(1<<0)|(1<<1)|(1<<5)|(1<<6)|(1<<13)|(1<<23),1057056,65568].map(r=>[r,closure(r)]);
let A=0n,B=0n,n=0,g=null,tight=0;
for(const [r,c,w] of K){if(closure(r)!==c||choose(r,25).length!==4||!bit(r,2)||!bit(c,18))throw Error("inadmissible fourth opening");A+=BigInt(format(w));}
for(const [r,c,w] of J){if(closure(r)!==c)throw Error("bad competitor");B+=BigInt(format(w));}
if(!(A>0n&&B<=10n*A))throw Error("mass budget");
function test(box,quota){
 let left=0n,right=0n;
 const fixedCount=fixed.filter(([r,c])=>box(r,c)).length;
 for(const [r,c,w] of K)left+=BigInt(w)*BigInt(Math.max(0,quota-fixedCount-Number(box(r,c))));
 for(const [r,c,w] of J)if(box(r,c))right+=BigInt(w);
 if(left>right)throw Error("undominated coordinate "+n);
 const slack=right-left; if(g===null||slack<g)g=slack;if(slack===0n)tight++;n++;
}
for(let i=0;i<25;i++){
 for(let j=0;j<30;j++)if(allowed(i,j))test((r,c)=>bit(r,i)&&bit(c,j),1);
 test(r=>bit(r,i),3);
}
for(let j=0;j<30;j++)test((r,c)=>bit(c,j),3);
if(n!==656)throw Error("dimension");
console.log(JSON.stringify({openings:K.length,competitors:J.length,coordinates:n,tight,openingMass:String(A),competitorMass:String(B),massSlack:String(10n*A-B),minimumDemandSlack:String(g),ratio:Number(B)/Number(A)}));
