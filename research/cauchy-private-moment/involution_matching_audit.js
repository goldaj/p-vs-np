const abs=x=>x<0n?-x:x;
function gcd(a,b){while(b)[a,b]=[b,a%b];return abs(a)}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error('div0');if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const zero=Q(0), plus=([a,b],[c,d])=>Q(a*d+b*c,b*d), minus=([a,b],[c,d])=>Q(a*d-b*c,b*d), times=([a,b],[c,d])=>Q(a*c,b*d), div=([a,b],[c,d])=>Q(a*d,b*c), neg=([a,b])=>[-a,b];
const sum=a=>a.reduce(plus,zero), nz=([n])=>n!==0n, tr=A=>A[0].map((_,j)=>A.map(r=>r[j])), mat=(r,c,f)=>Array.from({length:r},(_,i)=>Array.from({length:c},(_,j)=>f(i,j)));
const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>sum(A[i].map((a,k)=>times(a,B[k][j]))));
const sub=(A,B)=>mat(A.length,A[0].length,(i,j)=>minus(A[i][j],B[i][j]));
const minor=(A,i,j)=>A.filter((_,k)=>k!==i).map(row=>row.filter((_,l)=>l!==j));
function det(A){
 let B=A.map(r=>r.slice()),p=Q(1);
 for(let i=0;i<A.length;i++){
  let j=B.findIndex((r,k)=>k>=i&&nz(r[i])); if(j<0)return zero;
  if(i!==j){[B[i],B[j]]=[B[j],B[i]];p=neg(p)}
  let f=B[i][i];p=times(p,f);
  for(let k=i+1;k<B.length;k++){let a=div(B[k][i],f);for(let l=i+1;l<B.length;l++)B[k][l]=minus(B[k][l],times(a,B[i][l]));}
 }
 return p;
}
function inv(A){let d=det(A);return mat(A.length,A.length,(i,j)=>div((i+j)%2?neg(det(minor(A,j,i))):det(minor(A,j,i)),d))}

function* perms(xs){if(!xs.length)yield [];for(let i=0;i<xs.length;i++)for(let tail of perms(xs.filter((_,k)=>k!==i)))yield [xs[i],...tail]}
const eq=([a,b],[c,d])=>a===c&&b===d, one=Q(1);
const xs=[1,2,3,4,5].map(x=>Q(x));
const ysSets=[
 [-1,-2,-3,-4,-5].map(x=>Q(x)),
 [1,2,3,4,5].map(d=>Q(-1,d)),
 [7,11,17,29,53].map(x=>Q(x)),
 [-1,-2,-3,-4,-6].map(x=>Q(x))
];
const all=[0,1,2,3,4];
function rank(A){
 let B=A.map(a=>a.slice()),k=0;
 for(let j=0;j<A[0].length;j++){
  const p=B.findIndex((row,i)=>i>=k&&nz(row[j]));if(p<0)continue;
  [B[p],B[k]]=[B[k],B[p]];
  for(let i=k+1;i<B.length;i++){
   let c=div(B[i][j],B[k][j]);
   for(let h=j;h<A[0].length;h++)B[i][h]=minus(B[i][h],times(c,B[k][h]));
  }k++;
 }return k
}
const counts=[];
let tests=0;
for(const ysOrig of ysSets){
 let count=0;
 for(const ys of perms(ysOrig)){
  const C=mat(5,5,(i,j)=>div(one,minus(xs[i],ys[j])));
  const cross=all.slice(1).map(j=>div(times(minus(xs[0],xs[j]),minus(xs[0],ys[j])),
                                      times(minus(ys[0],xs[j]),minus(ys[0],ys[j]))));
  const ok=cross.every(z=>eq(z,cross[0]));
  const T=C.map(r=>r.slice());
  for(const i of all){
   const rem=all.filter(j=>j!==i), R=rem.slice(0,2), S=rem.slice(2);
   const p=inv(R.map(a=>S.map(b=>C[a][b])));
   T[i][i]=mul(mul([S.map(b=>C[i][b])],p),R.map(a=>[C[a][i]]))[0][0];
   if(eq(T[i][i],C[i][i]))throw Error("expected nonzero correction");
  }
  if((rank(T)===2)!==ok)throw Error("cross ratio");
  count+=+ok; tests++;
 }counts.push(count);
}
console.log(JSON.stringify({tests,counts}));
