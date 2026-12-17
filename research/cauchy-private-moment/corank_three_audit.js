"use strict";
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a||1n;}
function q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error('zero');if(d<0n){n=-n;d=-d;}let g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,q(-b[0],b[1])),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const from=(s)=>q(...s.split("/").map(BigInt));
function eliminate(M,pivotCols){M=M.map(row=>row.map(a=>[...a]));let r=0;for(let j=0;j<pivotCols&&r<M.length;j++){let i=M.findIndex((a,k)=>k>=r&&a[j][0]);if(i<0)continue;[M[i],M[r]]=[M[r],M[i]];let z=M[r][j];M[r]=M[r].map(a=>div(a,z));for(let k=0;k<M.length;k++)if(k!==r){let a=M[k][j];M[k]=M[k].map((x,l)=>sub(x,mul(a,M[r][l])));}r++;}return [r,M];}
const delta=["-162/202895","81/123760","-4/3465","81/17920","-1620/31031"].map(from);
const N=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>{
const it=q(i+1,36-(i+1)*(j+1));return i===j?add(it,delta[i]):it;
}));
const triples=[];for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)for(let c=b+1;c<5;c++)triples.push([a,b,c]);
for(const I of triples)for(const J of triples)if(eliminate(I.map(i=>J.map(j=>N[i][j])),3)[0]===3)throw Error("nonzero order-three minor");
if(eliminate([[N[0][2],N[0][3]],[N[1][2],N[1][3]]],2)[0]!==2)throw Error("no rank-two minor");
for(const n of [5,6,9,13]){
 const x=Array.from({length:n},(_,i)=>i<5?q(36,i+1):q(100+i)),y=Array.from({length:n},(_,i)=>i<5?q(i+1):q(-i-1));
 const v=x.map(u=>y.map(w=>div(q(1),sub(u,w))));
 const [full,B]=eliminate(v.map((r,i)=>[...r,...r.map((_,j)=>q(i===j?1:0))]),n);
 if(full!==n)throw Error("V singular");
 const A=B.map(r=>r.slice(n)), S=A.map((r,i)=>r.map((t,j)=>mul(t,sub(y[i],x[j]))));
 if(eliminate(S,n)[0]!==1||S.some(r=>r.some(a=>a[0]===0n)))throw Error("scaling failed");
 const W=A.map((r,i)=>r.map((t,j)=>i===j&&i<5?add(t,div(q(1),delta[i])):t));
 const rank=eliminate(W,n)[0];if(rank!==n-3)throw Error([n,rank]);console.log(JSON.stringify({n,rank}));
}
console.log("100 order-three minors vanish; one order-two minor is nonzero.");

const num=[0,4,3,8],den=[1,3,2,5],un=[1,3,2,5],ud=[1,1,1,3],vn=[1,-1,-1,-1],vd=[1,2,3,4];
let hits=0;
for(let i=0;i<4;i++)for(let j=0;j<4;j++){
 const difference=num[i]-(j+1)*den[i];if(difference===0)throw Error("pole collision");
 if(den[i]*ud[i]*vd[j]===un[i]*vn[j]*difference)hits++;
}
if(hits!==9)throw Error("wrong order-four count");
console.log(JSON.stringify({n:4,rank:1,agreements:hits,edits:16-hits}));
