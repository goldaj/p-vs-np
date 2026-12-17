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

const samples=[{"j":2,"q":6,"best":{"m":43,"r":20,"t":25,"d":23,"pen":0,"masks":[16926725,787081,5245970,10551828,20992264,3182784]}},{"j":2,"q":7,"best":{"m":58,"r":25,"t":29,"d":33,"pen":0,"masks":[16926725,787081,5245970,10551828,20992264,3182784,207232]}},{"j":4,"q":6,"best":{"m":48,"r":20,"t":24,"d":28,"pen":0,"masks":[18487296,98885,20996480,214036,9437848,6816262]}},{"j":24,"q":6,"best":{"m":48,"r":19,"t":27,"d":29,"pen":0,"masks":[5374482,20971852,1656864,3182784,8397460,594947]}}];
for(const {j,q,best} of samples){
 const E=allowed.map((r,i)=>r&~(1<<j)&~((A>>i)&1?ac:0)&~((B>>i)&1?bc:0));
 const L=best.masks.map(x=>top.find(([y])=>y===x)); assert(new Set(best.masks).size===q&&L.every(Boolean),'not distinct top slots');
 const n=range(25).map(i=>range(30).map(j=>L.filter(([x,y])=>((x>>i)&1)&&((y>>j)&1)).length));
 for(const [x,y] of L){
  let x0=0,y0=0;
  for(let i=0;i<25;i++)if((x>>i)&1)for(let k=0;k<30;k++)if(((y>>k)&1)&&((E[i]>>k)&1)&&n[i][k]===1){x0|=1<<i;y0|=1<<k;}
  assert(x===x0&&y===y0,'private cells fail a projection');
 }
 const e=n.map((row,i)=>row.map((v,k)=>Math.max(0,v-((E[i]>>k)&1))));
 const m=e.flat().reduce((s,x)=>s+x,0),r=e.reduce((s,row)=>s+Math.max(...row),0),t=range(30).reduce((s,k)=>s+Math.max(...e.map(row=>row[k])),0),d=m-Math.min(r,t);
 assert(m===best.m&&r===best.r&&t===best.t&&d===best.d,'witness metrics');
 assert(26047+282*d<=431*(56+4*q),'excess not disproved');
 console.log(JSON.stringify({j,q,m,r,t,d,masks:best.masks}));
}
