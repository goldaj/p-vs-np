import fs from "node:fs";
import assert from "node:assert/strict";
const masks=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const ALL=(1<<30)-1;
const allowed=masks.map(x=>ALL^x);
const A=[0,1,5,6,13,23].reduce((z,i)=>z|(1<<i),0), B=1024+64+32+2;
const U=1044,V=792320, blocked=10;
const pins=[[11,7],[12,12],[14,24],[17,27],[20,9]];
const mult=[1,1,1,1,1,5];
const colClose=r=>allowed.reduce((c,a,i)=>(r>>i&1)?c&a:c,ALL);
const rowClose=c=>allowed.reduce((r,a,i)=>(a&c)===c?r|(1<<i):r,0);
const residual=allowed.slice();
for(const r of [A,B,U,V]){
 const c=colClose(r);assert.equal(rowClose(c),r);
 for(let i=0;i<25;i++)if(r>>i&1)residual[i]&=~c;
}
const cells=[];for(let i=0;i<25;i++)for(let j=0;j<30;j++)if(residual[i]>>j&1)cells.push([i,j]);
assert.equal(cells.length,432);assert.equal(residual[blocked],0);
const u=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const D=u.D;assert(Number.isSafeInteger(D)&&D>0);
const mass=Array(6).fill(0),coverage=Array(432).fill(0);
for(const a of u.weights){
 assert(Number.isSafeInteger(a.group)&&0<=a.group&&a.group<6);
 assert(Number.isSafeInteger(a.numerator)&&a.numerator>=0);
 assert(a.r>0&&a.c>0&&!(a.r>>blocked&1)&&colClose(a.r)===a.c&&rowClose(a.c)===a.r);
 if(a.group<5){const [i,j]=pins[a.group];assert((a.r>>i&1)&&(a.c>>j&1));}
 mass[a.group]+=a.numerator;
 for(let h=0;h<432;h++){const [i,j]=cells[h];if((a.r>>i&1)&&(a.c>>j&1))coverage[h]+=a.numerator;}
}
assert(mass.every((w,g)=>w<=mult[g]*D));
const cap=coverage.reduce((s,c)=>s+Math.max(0,D-c),0);assert.equal(cap,u.numerator);
const result={D,upperNumerator:cap,integerUpper:Math.floor(cap/D),boxes:u.weights.length};
if(process.argv[3]==="--weighted"){
 const W=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
 assert.equal(W.numerators.length,432);
 assert(Number.isSafeInteger(W.D)&&W.D>0);
 const grid=Array.from({length:25},()=>Array(30).fill(0));
 let total=0;
 for(let h=0;h<432;h++){const [i,j]=cells[h],z=W.numerators[h];assert(Number.isSafeInteger(z)&&z>=0&&z<=W.D);total+=z;grid[i][j]=z;}
 const lut=grid.map(row=>Array.from({length:5},(_,g)=>Array.from({length:64},(_,mask)=>{
  let w=0;for(let j=0;j<6;j++)if(mask>>j&1)w+=row[6*g+j];return w;
 })));
 let C=new Set([ALL]);for(const a of allowed){for(const c of Array.from(C))C.add(c&a);}
 const maxima=Array(6).fill(0), eligible=Array(6).fill(0);
 for(const c of C){
  if(c===0||c===ALL)continue;const r=rowClose(c);
  if(r>>blocked&1)continue;
  eligible[5]++;
  let w=0;for(let i=0;i<25;i++)if(r>>i&1){
   for(let j=0;j<5;j++)w+=lut[i][j][(c>>(6*j))&63];
  }
  maxima[5]=Math.max(maxima[5],w);
  for(let g=0;g<5;g++){const [i,j]=pins[g];if((r>>i&1)&&(c>>j&1)){maxima[g]=Math.max(maxima[g],w);eligible[g]++;}}
 }
 assert.deepEqual(eligible,[17526,17530,17530,25198,17526,262930]);assert.deepEqual(maxima,W.maxima);
 const gap=total-maxima.reduce((s,v,g)=>s+mult[g]*v,0);assert.equal(gap,W.gap);assert(gap>0);
 Object.assign(result,{weightedGapNumerator:gap,weightedGapDenominator:W.D,weightedTotal:total,weightedMaxima:maxima,eligible});
}else if(process.argv[3]){
 const W=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
 const seen=new Set(), t=Array(25).fill(0);
 for(const [i,j] of W.cells){assert((residual[i]>>j)&1);assert(!seen.has(30*i+j));seen.add(30*i+j);t[i]|=1<<j;}
 const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n};
 let C=new Set([ALL]);for(const a of allowed){for(const c of Array.from(C))C.add(c&a);}
 const maxima=Array(6).fill(0);let n=0;
 for(const c of C){
  if(c===0||c===ALL)continue;const r=rowClose(c);
  if(r>>blocked&1)continue;
  n++;
  let w=0;for(let i=0;i<25;i++)if(r>>i&1)w+=pop(c&t[i]);
  maxima[5]=Math.max(maxima[5],w);
  for(let g=0;g<5;g++){const [i,j]=pins[g];if((r>>i&1)&&(c>>j&1))maxima[g]=Math.max(maxima[g],w);}
 }
 assert.equal(n,262930);assert.deepEqual(maxima,W.bounds);
 let d=seen.size-maxima.reduce((s,v,g)=>s+mult[g]*v,0);assert.equal(d,W.gap);
 Object.assign(result,{witnessDeficit:d,maxima,selected:seen.size});
}
console.log(JSON.stringify(result));
