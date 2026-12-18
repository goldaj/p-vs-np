// Node: exact integer/cyclotomic and finite-field audits.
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

const N=24;
const n0=()=>[0n,0n,0n,0n];
const add=(a,b)=>a.map((v,i)=>v+b[i]);
function mul(a,b){const t=[0n,0n,0n,0n,0n];for(let i=0;i<4;i++)if(a[i])for(let j=0;j<4;j++)if(b[j])t[(i+j)%5]+=a[i]*b[j]; return t.slice(0,4).map(n=>n-t[4]);}
const conj=a=>[a[0]-a[1],-a[1],a[3]-a[1],a[2]-a[1]];
const B=blocks.map(row=>row.map(h=>h.slice(0,4).map(v=>BigInt(v-h[4]))));
const Bt=Array.from({length:N},(_,j)=>B.map(row=>conj(row[j])));
function product(A,B){
 let R=A.map(a=>B[0].map(n0));
 for(let i=0;i<A.length;i++)for(let k=0;k<B.length;k++)if(A[i][k].some(v=>v))for(let j=0;j<B[0].length;j++)if(B[k][j].some(v=>v))R[i][j]=add(R[i][j],mul(A[i][k],B[k][j]));
 return R;
}
const G=product(Bt,B);
const eig=[];
let P=G;
for(let k=1;k<=N;k++){
 eig.push(P.reduce((a,row,i)=>add(a,row[i]),n0()));
 if(k<N)P=product(P,G);
}
let c=[[1n,0n,0n,0n]];
for(let k=1;k<=N;k++){let s=n0();for(let j=1;j<=k;j++)s=add(s,mul(c[k-j],eig[j-1]));if(s.some(x=>x%BigInt(k)))throw Error('Newton division');c.push(s.map(x=>-x/BigInt(k)));} 
if(c.some(u=>u.slice(1).some(x=>x)))throw Error('nonrational');
let poly=c.map(u=>u[0]),roots={};
for(let z=0;z<=2500;z++){
 let x=BigInt(z);
 while(poly.length>1){
  let d=[poly[0]];
  for(let i=1;i<poly.length-1;i++)d.push(poly[i]+x*d[i-1]);
  if(poly.at(-1)+x*d.at(-1))break;
  roots[z]=(roots[z]??0)+1;poly=d;
 }
}
console.log({trace:eig[0].map(String),roots,remainder:poly.map(String)});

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
console.log({boxes:rows.length,cells:n,ranks:[2,3,5,7,11,13].map(p=>[p,rank(p)])});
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

const P=idx.flat().map(()=>0); // derive exact translation index maps on valid cells
const aX=new Int16Array(n),aY=new Int16Array(n);
for(let pt=0;pt<25;pt++)for(let l=0;l<30;l++)if(idx[pt][l]!==undefined){
 const x=(pt/5)|0,y=pt%5,d=(l/5)|0,b=l%5,i=idx[pt][l];
 aX[i]=idx[mod(x+1)*5+y][5*d+mod(b+(d===5?1:-d))];
 aY[i]=idx[x*5+mod(y+1)][5*d+mod(b+(d===5?0:1))];
}
function basis(rows) {
 const piv=new Array(n),found=[];
 for(const a of rows){
  for(let i=0;i<n;i++)if(a[i]){
   const b=piv[i],v=a[i];
   if(!b){let u=1;while(v*u%5!==1)u++;for(let j=i;j<n;j++)a[j]=a[j]*u%5;piv[i]=a;found.push(a);break}
   for(let j=i;j<n;j++)a[j]=(20+a[j]-v*b[j])%5;
  }
 }
 return found;
}
function diff(a,P){let x=new Uint8Array(n);for(let i=0;i<n;i++)x[i]=(x[i]+5-a[i])%5,x[P[i]]=(x[P[i]]+a[i])%5;return x;}
let space=basis(rows.map(z=>{let a=new Uint8Array(n);for(let x of z)a[x]=1;return a})), profile=[space.length];
for(let T=1;T<=9;T++){space=basis(space.flatMap(a=>[diff(a,aX),diff(a,aY)]));profile.push(space.length);}
console.log({profile,graded:profile.slice(0,-1).map((x,i)=>x-profile[i+1])});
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

const P=idx.flat().map(()=>0); // derive exact translation index maps on valid cells
const aX=new Int16Array(n),aY=new Int16Array(n);
for(let pt=0;pt<25;pt++)for(let l=0;l<30;l++)if(idx[pt][l]!==undefined){
 const x=(pt/5)|0,y=pt%5,d=(l/5)|0,b=l%5,i=idx[pt][l];
 aX[i]=idx[mod(x+1)*5+y][5*d+mod(b+(d===5?1:-d))];
 aY[i]=idx[x*5+mod(y+1)][5*d+mod(b+(d===5?0:1))];
}
function basis(rows) {
 const piv=new Array(n),found=[];
 for(const a of rows){
  for(let i=0;i<n;i++)if(a[i]){
   const b=piv[i],v=a[i];
   if(!b){let u=1;while(v*u%5!==1)u++;for(let j=i;j<n;j++)a[j]=a[j]*u%5;piv[i]=a;found.push(a);break}
   for(let j=i;j<n;j++)a[j]=(20+a[j]-v*b[j])%5;
  }
 }
 return found;
}
function diff(a,P){let x=new Uint8Array(n);for(let i=0;i<n;i++)x[i]=(x[i]+5-a[i])%5,x[P[i]]=(x[P[i]]+a[i])%5;return x;}

const raw=rows.map(z=>{let a=new Uint8Array(n);for(let x of z)a[x]=1;return a});
let space=basis(raw.map(x=>x.slice()));
let I1=basis(space.flatMap(a=>[diff(a,aX),diff(a,aY)]));
const piv=new Array(n);
function add(a){
 for(let i=0;i<n;i++)if(a[i]){
  const b=piv[i],v=a[i];
  if(!b){let u=1;while(v*u%5!==1)u++;for(let j=i;j<n;j++)a[j]=a[j]*u%5;piv[i]=a;return true}
  for(let j=i;j<n;j++)a[j]=(20+a[j]-v*b[j])%5;
 }
 return false;
}
for(let a of I1){if(!add(a.slice()))throw Error('I1 not independent');}
let choices=[];
for(let [pos,m] of Array.from(ov).entries()){
 let P=pts(m);
 if(mod(P.reduce((s,p)=>s+((p/5)|0),0))||mod(P.reduce((s,p)=>s+p%5,0)))continue;
 if(add(raw[pos].slice()))choices.push([pos,m]);
}
const H=[];
for(let [pos] of choices){let g=raw[pos].slice();for(let x=0;x<5;x++){
 let h=g.slice();for(let y=0;y<5;y++){H.push(h);let a=new Uint8Array(n);for(let i=0;i<n;i++)a[aY[i]]=h[i];h=a;}
 let a=new Uint8Array(n);for(let i=0;i<n;i++)a[aX[i]]=g[i];g=a;
}}
let check=basis(H);
if(choices.length!==19||check.length!==397)throw Error('bad generator cert');
console.log({choices:choices.map(x=>x[1]),translationRank:check.length});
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

const P=idx.flat().map(()=>0); // derive exact translation index maps on valid cells
const aX=new Int16Array(n),aY=new Int16Array(n);
for(let pt=0;pt<25;pt++)for(let l=0;l<30;l++)if(idx[pt][l]!==undefined){
 const x=(pt/5)|0,y=pt%5,d=(l/5)|0,b=l%5,i=idx[pt][l];
 aX[i]=idx[mod(x+1)*5+y][5*d+mod(b+(d===5?1:-d))];
 aY[i]=idx[x*5+mod(y+1)][5*d+mod(b+(d===5?0:1))];
}
function basis(rows) {
 const piv=new Array(n),found=[];
 for(const a of rows){
  for(let i=0;i<n;i++)if(a[i]){
   const b=piv[i],v=a[i];
   if(!b){let u=1;while(v*u%5!==1)u++;for(let j=i;j<n;j++)a[j]=a[j]*u%5;piv[i]=a;found.push(a);break}
   for(let j=i;j<n;j++)a[j]=(20+a[j]-v*b[j])%5;
  }
 }
 return found;
}
function diff(a,P){let x=new Uint8Array(n);for(let i=0;i<n;i++)x[i]=(x[i]+5-a[i])%5,x[P[i]]=(x[P[i]]+a[i])%5;return x;}

const raw=rows.map(z=>{let a=new Uint8Array(n);for(let x of z)a[x]=1;return a});
let space=basis(raw.map(x=>x.slice()));
const W=Array.from({length:24},()=>new Uint8Array(n));
for(let pt=0;pt<25;pt++)for(let l=0;l<30;l++)if(idx[pt][l]!==undefined){
 const x=(pt/5)|0,y=pt%5,d=(l/5)|0,b=l%5,i=idx[pt][l];let o=mod(b-(d===5?x:mod(y-d*x)));
 W[d*4+o-1][i]=1;
}
let d=397+24-basis([...space.map(a=>a.slice()),...W.map(a=>a.slice())]).length;
let subset=space,filtration=[];
for(let i=0;i<9;i++){
 let n0=subset.length;
 filtration.push(n0+24-basis([...subset.map(a=>a.slice()),...W.map(a=>a.slice())]).length);
 subset=basis(subset.flatMap(a=>[diff(a,aX),diff(a,aY)]));
}
console.log({d,filtration});
}