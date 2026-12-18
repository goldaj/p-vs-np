"use strict";
const fs=require("fs");
const data=JSON.parse(fs.readFileSync(process.argv[2]??"FARKAS.json","utf8"));
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022848,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const ALL=(1<<30)-1,bt=(x,k)=>x>>k&1;const coords=[];
for(let i=0;i<25;i++){for(let j=0;j<30;j++)if(!bt(M[i],j))coords.push([i,j,1]);coords.push([i,-1,3]);}
for(let j=0;j<30;j++)coords.push([-1,j,3]);
const supports=(r,c,[i,j])=>(i<0||bt(r,i))&&(j<0||bt(c,j));
const col=r=>M.reduce((c,v,i)=>bt(r,i)?c&(ALL^v):c,ALL);
const fixed=[[0,1,5,6,13,23].reduce((r,i)=>r|1<<i,0),1057056,65568].map(r=>[r,col(r)]);
const merged=new Map();
for(const [r,c,w] of [...data.opening_weights,...data.competitor_weights]){
 const k=r+","+c,old=merged.get(k);merged.set(k,[r,c,BigInt(w)+(old?.[2]??0n)]);
 if(c!==col(r)||!c||M.some((v,i)=>!bt(r,i)&&!(v&c)))throw Error("box closure");
}
const A=data.opening_weights.reduce((s,[r,c,w])=>s+BigInt(w),0n), B=[...merged.values()].reduce((s,[r,c,w])=>s+w,0n);
let tight=0;for(const t of coords){
 const left=A*BigInt(Math.max(0,t[2]-fixed.reduce((s,[r,c])=>s+Number(supports(r,c,t)),0)));
 const right=[...merged.values()].reduce((s,[r,c,w])=>s+(supports(r,c,t)?w:0n),0n);
 if(left>right)throw Error("bad pooled coverage");if(left===right)tight++;
}
function census(N){const out=new Set();for(let x=0;x<25;x++)if(x!==2)for(let y=x+1;y<25;y++)if(y!==2)for(let z=y+1;z<25;z++)if(z!==2){
 const r=1<<2|1<<x|1<<y|1<<z,c=ALL^(N[2]|N[x]|N[y]|N[z]);if(!bt(c,18))continue;let r0=0;for(let i=0;i<25;i++)if(!(N[i]&c))r0|=1<<i;if(r===r0)out.add(r+","+c);
}return out;}
const b=census(M),v=census(M.map((m,i)=>i===7?m|4:m));if(v.size!==b.size||[...b].some(x=>!v.has(x)))throw Error("variant choices");
const row7=[...b].filter(x=>bt(+x.split(",")[0],7)).length;
if(B>=11n*A)throw Error("budget");
console.log(JSON.stringify({coordinates:coords.length,merged:merged.size,A:String(A),B:String(B),tight,slack:String(11n*A-B),choices:b.size,row7}));
