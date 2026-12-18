import fs from "node:fs";
import assert from "node:assert/strict";
// Usage: node verify.mjs dual.json [witness.json].
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const ALL=(1<<30)-1;
const allowed=M.map(x=>ALL^x);
const rowMask=xs=>xs.reduce((s,i)=>s|1<<i,0);
const closingColumns=rm=>allowed.reduce((s,r,i)=>(rm>>i)&1?s&r:s,ALL);
const closingRows=cm=>allowed.reduce((s,r,i)=>(cm&r)===cm?s|1<<i:s,0);
const A=rowMask([0,1,5,6,13,23]),B=rowMask([1,5,10,19]), ac=closingColumns(A),bc=closingColumns(B);
assert.equal(ac,rowMask([2,4,7,8,12,19,23,24,28]));assert.equal(B,525346);
const residual=allowed.map((r,i)=>r&~((((A>>i)&1)?ac:0)|(((B>>i)&1)?bc:0)));
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n};
assert.equal(residual.reduce((s,r)=>s+pop(r),0),508);
const {weights,weight_sum,max_box_price}=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
assert.equal(weights.length,25);
let sum=0;
for(let i=0;i<25;i++){
 assert.equal(weights[i].length,30);
 for(let j=0;j<30;j++){const v=weights[i][j];assert(Number.isSafeInteger(v)&&v>=0);assert((residual[i]>>j&1)||v===0);sum+=v;}
}
assert.equal(sum,weight_sum);
const prices=weights.map(w=>Array.from({length:5},(_,g)=>Array.from({length:64},(_,mask)=>{
 let s=0;for(let j=0;j<6;j++)if(mask>>j&1)s+=w[6*g+j];return s;
})));
let intersections=new Set([ALL]);for(const r of allowed){for(const x of Array.from(intersections))intersections.add(x&r);}
let peak=0,n=0;
for(const c of intersections){
 if(c===0||c===ALL)continue;
 const rm=closingRows(c);
 assert(rm!==0&&closingColumns(rm)===c);
 let s=0;
 for(let i=0;i<25;i++)if(rm>>i&1){
  for(let j=0;j<5;j++)s+=prices[i][j][(c>>(6*j))&63];
 }
 peak=Math.max(peak,s);n++;
}
assert.equal(n,360905);assert.equal(peak,max_box_price);
const result={candidates:n,weight_sum:sum,max_box_price:peak,exact_lower:Math.ceil(sum/peak)};
if(process.argv[3]){
 const W=JSON.parse(fs.readFileSync(process.argv[3],"utf8")), done=Array(25).fill(0);
 for(const [rm,cm] of W){
  assert(Number.isSafeInteger(rm)&&Number.isSafeInteger(cm)&&rm>0&&cm>0);
  assert.equal(closingRows(cm),rm);assert.equal(closingColumns(rm),cm);
  for(let i=0;i<25;i++)if(rm>>i&1)done[i]|=cm;
 }
 for(let i=0;i<25;i++)assert.equal(done[i]&residual[i],residual[i]);
 result.verified_upper=W.length;
}
console.log(JSON.stringify(result));
