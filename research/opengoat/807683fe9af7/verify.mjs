// Reproduce with node verify.mjs. Exact ranks over F_2.
const rank = rows => {
 const a=rows.slice(); let p=0;
 for(let j=0;j<a.length;j++){
  const i=a.findIndex((r,i)=>i>=p&&(r>>j&1));
  if(i<0)continue;
  [a[i],a[p]]=[a[p],a[i]];
  for(let k=p+1;k<a.length;k++)if(a[k]>>j&1)a[k]^=a[p];
  p++;
 }
 return p;
};
function residual(n,D,C){
 return Array.from({length:n*n},(_,ij)=>{
  const i=(ij/n)|0,j=ij%n;
  let row=1<<ij;
  for(let vu=0;vu<n*n;vu++){
   const v=(vu/n)|0,u=vu%n;
   for(let h=0;h<D.length;h++)
    if((D[h]>>(i*n+u)&1)&&(C[h]>>(j*n+v)&1))row^=1<<vu;
  }
  return row;
 });
}
let min2=4;
for(let d=0;d<256;d++)for(let c=0;c<256;c++)min2=Math.min(min2,rank(residual(2,[d&15,d>>4],[c&15,c>>4])));
if(min2!==1)throw Error('n=2');
let seed=2036010;
const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
let cases=0;
for(let n=2;n<=5;n++){
 let upper=0, id=0;
 for(let i=0;i<n;i++){id|=1<<(i*n+i);for(let j=i;j<n;j++)upper|=1<<(i*n+j);}
 if(rank(residual(n,[id],[id]))!==n*(n-1)/2)throw Error('tight swap');
 for(let i=0;i<2000;i++){
  const mask=(1<<(n*n))-1;
  const D=Array.from({length:3},()=>rand()&upper);
  const C=Array.from({length:3},()=>rand()&mask);
  if(rank(residual(n,D,C))<n*(n-1)/2)throw Error('three triangular terms');
  cases++;
 }
}
console.log(JSON.stringify({exhaustive_two_terms_n2:65536,minimum_rank_n2:min2,fixed_seed_triangular_cases:cases,tight_swap_n2_to_5:true}));
