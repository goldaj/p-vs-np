// node check.mjs; verifies the low-degree periodic lift and block assignment
function C(L,M,w){
 let p=Array.from({length:M},(_,r)=>Number((L+((r-L)%M+M)%M)%3===0)),c=[];
 for(let d=0;d<M;d++){c.push(p[0]);p=p.slice(1).map((x,i)=>x^p[i]);}
 return c;
}
function bin(w,M){return Array.from({length:M},(_,d)=>Number((w&d)===d));}
function times(a,b){const r=new Int8Array(a.length);for(let i=0;i<a.length;i++)if(a[i])
 for(let j=0;j+i<a.length;j++)r[i+j]^=b[j]; return r;}
function dot(c,a){return c.reduce((v,x,i)=>v^(x&a[i]),0);}
let N=0, W=0, E=0;
for(let n=2;n<=12;n++)for(let h=1;h<=n;h++){
 const M=2**Math.floor(Math.log2(n/h)),L=Math.floor((n-M)/2);
 const coeff=C(L,M);
 for(let x=0;x<2**n;x++){
  const B=Array.from({length:M},(_,i)=>Array.from({length:h},(_,j)=>(x>>(i*h+j))&1).reduce((a,b)=>a+b,0));
  const tail=Array.from({length:n-M*h},(_,j)=>(x>>(M*h+j))&1).reduce((a,b)=>a+b,0);
  const w=B.reduce((s,x)=>s+x,tail);
  const P=dot(coeff,bin(w,M));
  let Q=0;
  for(let i=0;i<M;i++){
   let init=bin(B.slice(i+1).reduce((s,x)=>s+x,tail),M);
   for(let j=0;j<i;j++){const v=bin(B[j],M);v[0]^=1;init=times(init,v);}
   Q^=dot(coeff,init);
  }
  if(P!==Q)throw Error('partition failed');
  if(w>=L&&w<L+M){if(Q!==Number(w%3===0))throw Error('window failed');W++;}
  else if(Q!==Number(w%3===0))E++;
  N++;
 }
}
console.log(N+' input cases, '+W+' within-window agreements, '+E+' allowed outside-window errors');
