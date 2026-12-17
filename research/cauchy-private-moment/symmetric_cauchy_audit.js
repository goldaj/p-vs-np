"use strict";
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a||1n;}
function q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error('zero');if(d<0n){n=-n;d=-d;}let g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,q(-b[0],b[1])),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),neg=a=>q(-a[0],a[1]);
function eliminate(M,pivotCols){M=M.map(row=>row.map(a=>[...a]));let r=0;for(let j=0;j<pivotCols&&r<M.length;j++){let i=M.findIndex((a,k)=>k>=r&&a[j][0]);if(i<0)continue;[M[i],M[r]]=[M[r],M[i]];let z=M[r][j];M[r]=M[r].map(a=>div(a,z));for(let k=0;k<M.length;k++)if(k!==r){let a=M[k][j];M[k]=M[k].map((x,l)=>sub(x,mul(a,M[r][l])));}r++;}return [r,M];}
const prod=xs=>xs.reduce(mul,q(1));
for(const [n,d,ragged] of [[1,1,false],[3,2,false],[5,3,false],[7,4,false],[11,5,true],[11,6,true],[16,8,true],[17,9,true]]){
 const s=2*d-1,t=Array.from({length:n},(_,i)=>ragged?q((i+1)*(i+1),i+2):q(i+1));
 const all=t.map((_,i)=>i), ix=all.filter(i=>i%2===0).concat(all.filter(i=>i%2)).slice(0,s).sort((a,b)=>a-b);
 const A=t.map(u=>t.map(v=>div(q(1),add(u,v))));
 const [ar,G]=eliminate(A.map((row,i)=>[...row,...row.map((_,j)=>q(i===j?1:0))]),n);
 if(ar!==n)throw Error("A singular");
 const V=G.map(row=>row.slice(n)); const w=ix.map(i=>t[i]);
 const D=w.map((u,h)=>div(prod(w.filter((_,k)=>k!==h).map(v=>sub(u,v))),prod(w.map(v=>sub(neg(u),v)))));
 const N=ix.map((i,a)=>ix.map((j,b)=>i===j?add(A[i][j],D[a]):A[i][j]));
 if(eliminate(N,s)[0]!==d-1)throw Error("completed block wrong rank");
 const rec=new Map(ix.map((i,a)=>[i,div(q(1),mul(D[a],mul(V[i][i],add(t[i],t[i]))))]));
 const W=A.map((row,i)=>row.map((v,j)=>i===j&&rec.has(i)?add(v,rec.get(i)):v));
 const rank=eliminate(W,n)[0];if(rank!==n-d)throw Error("wrong final rank");
 let edits=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(sub(A[i][j],W[i][j])[0]!==0n)edits++;if(edits!==s)throw Error("wrong edits");
 console.log(JSON.stringify({n,d,ragged,rank,edits,ix}));
}
