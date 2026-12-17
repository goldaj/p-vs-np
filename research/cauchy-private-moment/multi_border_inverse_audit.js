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
let dense=0,sharp=0,cofs=0;
for(let r=1;r<=4;r++)for(let m=r+1;m<=6;m++)for(let seed=0;seed<5;seed++){
 const C=(i,j)=>Q(1,1+seed+i*i+3*i+j*j+5*j);
 const A=mat(m,m,C),U=mat(m,r,(i,j)=>C(i,m+j)),V=mat(r,m,(i,j)=>C(m+i,j));
 const G=mat(r,r,(i,j)=>Q(((3*i+7*j+seed)%7)-3));
 function count(T){let invT=inv(T);cofs+=m*m;const z=A=>Math.max(...A.map(r=>r.filter(x=>!nz(x)).length));return Math.max(z(invT),z(tr(invT)))}
 let T=sub(A,mul(mul(U,G),V));
 if(nz(det(T))){if(count(T)>r)throw Error('dense');dense++}
 if(m===r+1){
  const p=mat(r,1,i=>i===0?div(Q(1),U[0][0]):zero);
  const VJ=V.map(b=>b.slice(1)),g=mul([A[0].slice(1)],inv(VJ));
  T=sub(A,mul(mul(U,mul(p,g)),V));
  if(!nz(det(T))||count(T)!==r)throw Error('sharp');sharp++;
 }
}
console.log(JSON.stringify({dense,sharp,cofs}));
