// Node 20+: node audit.js. Inputs are the 25 public forbidden-column masks.
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const F=(1<<30)-1, allowed=M.map(x=>F^x), mod5=x=>(x+50)%5;
const range=n=>Array.from({length:n},(_,i)=>i);
const pack=xs=>xs.reduce((s,j)=>s|(1<<j),0);
const p=x=>{let n=0;while(x){x&=x-1;n++;}return n};
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const C=range(30).map(j=>pack(range(25).filter(i=>(M[i]>>j)&1)));
assert(M.every((m,i)=>{
 const x=Math.floor(i/5),y=i%5;
 return m===pack([...range(5).map(k=>5*k+mod5(y-k*x)),25+x]);
}),'not the asserted affine line incidence');
let ys=new Set([F]);
for(const r of allowed)for(const y of [...ys])ys.add(y&r);
const R=[];
for(const y of ys)if(y){
 const x=pack(range(25).filter(i=>(allowed[i]&y)===y));
 if(x)R.push([x,y,p(x)*p(y)]);
}
assert(R.length===360905&&Math.max(...R.map(r=>r[2]).slice(0,10000))<=54&&R.every(r=>r[2]<=54),'closed rectangle enumeration');
const top=R.filter(r=>r[2]===54), known=new Set(top.map(r=>r[0]));
assert(top.length===1000&&top.every(([x,y])=>p(x)===6&&p(y)===9),'top shapes');
const A=pack([0,1,5,6,13,23]), B=pack([5,10,15,18]);
const ac=pack([2,4,7,8,12,19,23,24,28]), bc=pack([1,2,4,6,10,15,18,20,24,25,29]);
const apply=(m,P)=>pack(range(25).filter(i=>(m>>i)&1).map(i=>P[i]));
let group=0,stabilizer=0;
const orbit=new Set(), seed=3238;
for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++)if(mod5(a*d-b*c)){
 for(let u=0;u<5;u++)for(let v=0;v<5;v++){
  const P=range(25).map(i=>{const x=Math.floor(i/5),y=i%5;return 5*mod5(a*x+b*y+u)+mod5(c*x+d*y+v)});
  group++; orbit.add(apply(seed,P)); if(apply(A,P)===A&&apply(B,P)===B)stabilizer++;
 }
}
assert(group===12000&&stabilizer===1&&orbit.size===1000&&[...orbit].every(x=>known.has(x)),'affine orbit or anchor stabilizer');
const filtered=[2,4,24].map(j=>{
 const E=allowed.map((row,i)=>row&~(1<<j)&~((A>>i)&1?ac:0)&~((B>>i)&1?bc:0));
 const list=top.filter(([x,y])=>{
  let seen=0;for(let i=0;i<25;i++)if((x>>i)&1){const mask=E[i]&y;if(!mask)return false;seen|=mask;}
  return seen===y;
 });
 const Esize=E.reduce((s,r)=>s+p(r),0);
 assert(Esize===494&&list.length===698,'residual projection filter');
 return {omittedColumn:j, Esize, numCandidates:list.length};
});
const n=top.length,Q=top.findIndex(([x])=>x===seed);
const O=Array.from({length:n},(_,i)=>Uint8Array.from(top,([x,y])=>p(x&top[i][0])*p(y&top[i][1])));
function search(k,cap){
 let nodes=0,W=null;
 function dfs(A,C,rows,b){
  nodes++;if(A.length===k){W=A.map(i=>top[i].slice(0,2));return true}
  if(A.length+C.length<k)return false;
  for(let j=0;j<C.length;j++){
   if(A.length+C.length-j<k)return false;
   const i=C[j],[x,y]=top[i];
   let d=0;for(let h=0;h<25;h++)if((x>>h)&1)d+=p(rows[h]&y);
   if(d>b)continue;
   const rr=rows.slice();for(let h=0;h<25;h++)if((x>>h)&1)rr[h]|=y;
   if(dfs([...A,i],C.slice(j+1).filter(u=>O[u][i]<=b-d),rr,b-d))return true;
  }
  return false;
 }
 dfs([Q],range(n).filter(j=>j!==Q&&O[Q][j]<=cap),range(25).map(i=>(top[Q][0]>>i)&1?top[Q][1]:0),cap);
 return {k,cap,nodes,W};
}
const checks=[search(4,0),search(5,6),search(5,7)];
assert(checks[0].W&&!checks[1].W&&checks[2].W,'minimum repeat counts');
console.log(JSON.stringify({top:n,stabilizer,filtered,checks},null,2));
