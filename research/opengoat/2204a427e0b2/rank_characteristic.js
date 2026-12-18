// Run with Node.js. No dependencies or network. Integers used throughout.
'use strict';
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const bits=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(x>>i)&1);
function phases(n,m,w){
  const ll=bits(w,n+m),rr=bits(((1<<(n+m))-1)^w,n+m);
  assert(ll.length===n,'bad order');
  return (a,b)=>bits(a,n).reduce((k,i)=>k+bits(b,m).filter(j=>rr[j]<ll[i]).length,0)%2;
}
function binary(A,B,q){return A.slice(1).map(a=>B.slice(1).map(b=>q(a,b)))}
function rank(A,p){
  if(!A.length||!A[0].length)return 0;
  let a=A.map(r=>r.slice()), r=0;
  for(let j=0;j<a[0].length&&r<a.length;j++){
    let i=r;while(i<a.length&&!a[i][j])i++;
    if(i===a.length)continue;
    [a[r],a[i]]=[a[i],a[r]];
    const q=a[r][j];
    for(let z=r+1;z<a.length;z++)if(a[z][j]){
      const k=a[z][j];
      for(let l=j;l<a[0].length;l++)a[z][l]=(q*a[z][l]-k*a[r][l]+p*p)%p;
    }
    r++;
  }
  return r;
}
function support(n,edges){
  const e=Array.from({length:n},()=>Array(n).fill(0));
  for(const [i,j] of edges)e[i][j]=1;
  const a=Array(1<<n).fill(0);a[0]=1;
  for(let s=1;s<a.length;s++)if(bits(s,n).length%2===0){
    const [i,...rest]=bits(s,n);
    rest.forEach((j,k)=>a[s]+=(k%2?-1:1)*e[i][j]*a[s^(1<<i)^(1<<j)]);
  }
  assert(a.every(x=>!x||(x%3!==0&&x%5!==0)),'support is not constant');
  return a.flatMap((x,i)=>x?[i]:[]);
}
function det(A){
  let a=A.map(x=>x.map(BigInt)),sgn=1n,d=1n;
  for(let j=0;j<a.length-1;j++){
    let i=a.findIndex((r,k)=>k>=j&&r[j]!==0n);if(i<0)return 0n;
    if(i!==j){[a[i],a[j]]=[a[j],a[i]];sgn=-sgn}
    let v=a[j][j];
    for(let k=j+1;k<a.length;k++){
      for(let l=j+1;l<a.length;l++){
        let x=a[k][l]*v-a[k][j]*a[j][l];
        assert(x%d===0n,'nonexact Bareiss division');
        a[k][l]=x/d;
      }
      a[k][j]=0n;
    }
    d=v;
  }
  return sgn*a.at(-1).at(-1);
}
const eL=[[0,1],[0,4],[1,3],[1,4],[2,3],[2,4]];
const eR=[[0,1],[0,2],[1,2],[1,3],[2,3],[2,4],[3,4]];
const sL=support(5,eL),sR=support(5,eR),q5=phases(5,5,341);
const matrix=binary(sL,sR,q5);
assert(rank(matrix,3)===9&&rank(matrix,5)===10,'rank mismatch');
assert(det(sL.map(x=>sR.map(y=>q5(x,y)?-1:1)))===196608n,'determinant mismatch');

const edgeMasks=[3,5,6,9,10,12],ss=[];
for(let i=0;i<64;i++){
  const m=bits(i,6).map(k=>edgeMasks[k]);
  const match=+[3,12].every(x=>m.includes(x))+[5,10].every(x=>m.includes(x))+[6,9].every(x=>m.includes(x));
  if(match!==1)ss.push([0,...m]);
  if(match>0)ss.push([0,...m,15]);
}
assert(ss.length===74,'wrong support coverage');
let tested=0;const hist={};
for(let w=0;w<256;w++)if(bits(w,8).length===4){
  const phase=phases(4,4,w);
  const tab=Array.from({length:16},(_,x)=>Array.from({length:16},(_,y)=>phase(x,y)));
  for(const a of ss)for(const b of ss){
    const M=binary(a,b,(x,y)=>tab[x][y]),r=rank(M,37);
    for(const p of [3,5,7,11,13,17,19,23,29,31])assert(rank(M,p)===r,'unexpected rank drop');
    hist[r]=(hist[r]??0)+1;tested++;
  }
}
assert(tested===383320,'wrong coverage');
console.log(JSON.stringify({tested,hist,sL,sR,rank3:10,rank5:11,determinant:196608},null,2));
