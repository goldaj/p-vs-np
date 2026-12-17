const n=64;
function hh(deg){
 let d=deg.map((x,i)=>[i,x]), A=Array.from({length:d.length},()=>Array(d.length).fill(0));
 while(d.length){d.sort((a,b)=>b[1]-a[1]||a[0]-b[0]);let [u,k]=d.shift();if(k<0||k>d.length)throw Error('not graphical');
  for(let i=0;i<k;i++){let [v,l]=d[i];if(l<=0)throw Error('not graphical');A[u][v]=A[v][u]=1;d[i][1]--;}
 }return A
}
function bipart(left,right){
 let d=right.map((x,i)=>[i,x]), A=Array.from({length:left.length},()=>Array(right.length).fill(0));
 for(let u=0;u<left.length;u++){d.sort((a,b)=>b[1]-a[1]||a[0]-b[0]);const k=left[u];for(let i=0;i<k;i++){let [v,l]=d[i];if(l<=0)throw Error('not bipartite-graphical');A[u][v]=1;d[i][1]--}}
 if(d.some(a=>a[1]!==0))throw Error('nonzero degree');return A;
}
const p=Array.from({length:n},(_,i)=>i<38?[13,164]:[14,i<56?170:171]);
const X=bipart(Array(38).fill(8),Array.from({length:26},(_,j)=>j<18?12:11));
const G=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
 if(i<38&&j<38)return +((j-i+38)%38<5);
 if(i<38)return X[i][j-38];
 if(j<38)return X[j][i-38];
 const k=(j-i+26)%26;
 return +(k===1||k===2||(i>=56&&j===i));
}));
for(const trans of [false,true])for(let i=0;i<n;i++){
 let d=0,w=0;
 for(let j=0;j<n;j++)if(trans?G[j][i]:G[i][j]){d++;w+=p[j][0]-1}
 if(d!==p[i][0]||w!==p[i][1])throw Error('degree or wedge mismatch');
}
const H=hh(p.map(a=>a[1]-126));
for(let i=0;i<n;i++)if(H[i].reduce((a,b)=>a+b,0)+126!==p[i][1])throw Error('common-codegree candidate');
let mismatch=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 let q=0;for(let k=0;k<n;k++)q+=G[i][k]*G[j][k];
 mismatch+=+(q!==2+H[i][j]);
}
console.log(JSON.stringify({edges:858,commonCodegreeTableSymmetric:true,notRealizedByConstructedGraph:mismatch}));

for (const trans of [false,true]) {
 const edge=(i,j)=>trans?G[j][i]:G[i][j];
 let histogram={}, failed=0, maximumLocalExcess=0, unorderedDefect=0;
 for(let i=0;i<n;i++){
  let local=0;
  for(let j=0;j<n;j++)if(i!==j){
   let t=0;for(let k=0;k<n;k++)t+=edge(i,k)*edge(j,k);
   const term=Math.max(t*(t-1)/2-1,0); local+=term;
   if(i<j){histogram[t]=(histogram[t]??0)+1;unorderedDefect+=term-2*t+4;}
  }
  const d=p[i][0], excess=local-(d*(d-1)/2-1);
  failed+=+(excess>0); maximumLocalExcess=Math.max(maximumLocalExcess,excess);
 }
 if(failed!==64||maximumLocalExcess!==282||unorderedDefect!==6525)throw Error('full-star diagnostics mismatch');
 console.log(JSON.stringify({trans,histogram,failed,maximumLocalExcess,unorderedDefect}));
}
