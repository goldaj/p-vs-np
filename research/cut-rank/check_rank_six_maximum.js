const r=6, N=63, base=[1,2,4,8,16,32];
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
const labels=Array.from({length:63},(_,i)=>i+1).sort((a,b)=>pop(a)-pop(b)||a-b);
const B=C=>{const g=new Uint8Array(6);let d=0;for(let x of C)while(x){const j=Math.floor(Math.log2(x));if(g[j])x^=g[j];else{g[j]=x;d++;break;}}return d};
let nodes=0,Ctested=0,rext=0,best=30,witness=null,bestRelaxed=0;
const C=[], d=new Uint8Array(6), pairs=new Uint8Array(36);
function withCols(){
 if(d.some(x=>x<2)||B(C)<6)return;
 Ctested++;
 const coldeg=C.map(pop), supports=base.map(a=>C.reduce((s,b,j)=>s|((pop(a&b)&1)<<j),0));
 const Q=[];
 for(let a=1;a<=63;a++)if(!base.includes(a)){
   let s=C.reduce((m,b,j)=>m|((pop(a&b)&1)<<j),0), k=pop(s);
   if(k<2||k>3||supports.some(t=>pop(t&s)>1))continue;
   let J=C.map((_,j)=>j).filter(j=>s>>j&1);
   if(J.some(j=>coldeg[j]>=3))continue;
   Q.push({a,s,k,J});
 }
 bestRelaxed=Math.max(bestRelaxed,coldeg.reduce((s,z)=>s+z,0)+3*Q.length);
 const added=[];
 function dfs(i,E){
   rext++;
   if(E+3*(Q.length-i)<=best)return;
   if(E>best&&coldeg.every(z=>z>=2)){
     best=E;witness={R:[...base,...added.map(x=>x.a)],C:C.slice()};
   }
   for(let j=i;j<Q.length;j++){
    const q=Q[j];
    if(q.J.some(k=>coldeg[k]===3)||added.some(x=>pop(x.s&q.s)>1))continue;
    for(let k of q.J)coldeg[k]++;added.push(q);dfs(j+1,E+q.k);added.pop();for(let k of q.J)coldeg[k]--;
   }
 }
 dfs(0,coldeg.reduce((s,z)=>s+z,0));
}
function gen(i,left){
 nodes++;
 if(C.length>=11)withCols();
 if(C.length===12||i>=63)return;
 const unusedSingles=Math.max(0,6-i), need=11-C.length;
 if(2*need-Math.min(need,unusedSingles)>left)return;
 for(let j=i;j<63;j++){
  const a=labels[j], w=pop(a);
  if(w>left)break;
  const J=base.map((b,k)=>a&b?k:-1).filter(k=>k>=0);
  if(J.some(k=>d[k]===3))continue;
  let bad=false;for(let x=0;x<J.length;x++)for(let y=x+1;y<J.length;y++)if(pairs[6*J[x]+J[y]])bad=true;
  if(bad)continue;
  for(let k of J)d[k]++;
  for(let x=0;x<J.length;x++)for(let y=x+1;y<J.length;y++)pairs[6*J[x]+J[y]]=1;
  C.push(a);gen(j+1,left-w);C.pop();
  for(let k of J)d[k]--;
  for(let x=0;x<J.length;x++)for(let y=x+1;y<J.length;y++)pairs[6*J[x]+J[y]]=0;
 }
}
gen(0,18);
console.log(JSON.stringify({nodes,Ctested,rext,best,bestRelaxed,witness}));
