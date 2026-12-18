// Node with BigInt exact integer arithmetic.
{
const mod=(x,p=5)=>((x%p)+p)%p;
const base=[]; for(let x=0;x<5;x++)for(let y=0;y<5;y++)if(mod(x*x-2*y*y)===1)base.push([x,y]);
const ov=new Set();
for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++)if(mod(a*d-b*c)){ const e=0,f=0;
 let mask=0;for(let [x,y] of base)mask|=1<<(mod(a*x+b*y+e)*5+mod(c*x+d*y+f));ov.add(mask)
}
const pts=m=>Array.from({length:25},(_,i)=>i).filter(i=>m>>i&1);
const incid=(p,l)=>{let x=(p/5)|0,y=p%5,a=(l/5)|0,b=l%5;return (a===5?x:mod(y-a*x))===b;};
const blocks = Array.from(ov,m=>{
 let P=pts(m),L=Array.from({length:30},(_,i)=>i).filter(l=>P.every(p=>!incid(p,l)));
 const h=Array.from({length:24},()=>Array(5).fill(0));
 for(let q of P)for(let ell of L){
  let x=(q/5)|0,y=q%5,d=(ell/5)|0,b=ell%5;
  let o=mod(b-(d===5?x:mod(y-d*x)));
  if(!o)throw Error('incidence');
  h[4*d+o-1][x]++;
 }
 return h;
});
function rank(A) {
 let r=0,prev=1n,q=A[0].length;
 for(let j=0;j<q;j++){
  const i=A.findIndex((a,i)=>i>=r&&a[j]!==0n);
  if(i<0)continue;
  [A[r],A[i]]=[A[i],A[r]];
  const p=A[r][j];
  for(let k=r+1;k<A.length;k++){
   const a=A[k][j];
   for(let l=j+1;l<q;l++){
    const u=p*A[k][l]-a*A[r][l];
    if(u%prev)throw Error('inexact Bareiss division');
    A[k][l]=u/prev;
   }
   A[k][j]=0n;
  }
  prev=p;r++;
 }
 return r;
}
const zero=rank(blocks.map(row=>row.map(h=>BigInt(h.reduce((a,b)=>a+b,0)))));
const expanded=blocks.flatMap(row=>Array.from({length:4},(_,j)=>row.flatMap(h=>Array.from({length:4},(_,b)=>BigInt(h[mod(j-b)]-h[mod(4-b)])))));
const r=rank(expanded);
if(r%4)throw Error('not a K-linear rank');
console.log({centered:ov.size,zero,expanded:r,nonzero:r/4,rationalRank:zero+24*r/4});
}
{
const mod=(x,p=5)=>((x%p)+p)%p;
const base=[]; for(let x=0;x<5;x++)for(let y=0;y<5;y++)if(mod(x*x-2*y*y)===1)base.push([x,y]);
const ov=new Set();
for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++)if(mod(a*d-b*c))for(let e=0;e<5;e++)for(let f=0;f<5;f++){
 let mask=0;for(let [x,y] of base)mask|=1<<(mod(a*x+b*y+e)*5+mod(c*x+d*y+f));ov.add(mask)
}
const pts=m=>Array.from({length:25},(_,i)=>i).filter(i=>m>>i&1);
const incid=(p,l)=>{let x=(p/5)|0,y=p%5,a=(l/5)|0,b=l%5;return (a===5?x:mod(y-a*x))===b;};
const idx=Array.from({length:25},()=>Array(30));let n=0;for(let p=0;p<25;p++)for(let l=0;l<30;l++)if(!incid(p,l))idx[p][l]=n++;
let rows=[];
for(let m of ov){
 let P=pts(m),L=Array.from({length:30},(_,i)=>i).filter(l=>P.every(p=>!incid(p,l)));
 if(P.length!==6||L.length!==9)throw Error('wrong conic');
 rows.push(P.flatMap(p=>L.map(l=>idx[p][l])));
}
function rank(p) {
 const piv=new Array(n);let r=0;
 for(let row of rows){
  const a=new Uint8Array(n);for(let i of row)a[i]=1;
  for(let i=0;i<n;i++)if(a[i]){
   const b=piv[i],v=a[i];
   if(!b){let u=1;while(v*u%p!==1)u++;for(let j=i;j<n;j++)a[j]=a[j]*u%p;piv[i]=a;r++;break}
   for(let j=i;j<n;j++)a[j]=((p-1)*p+a[j]-v*b[j])%p;
  }
 }
 return r;
}
console.log({boxes:rows.length,cells:n,ranks:[2,3,5,7,11].map(p=>[p,rank(p)])});
}
