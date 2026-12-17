// Node.js, no dependencies. Tests normalized dense-axis Cartesian ratios in F8.
function mul(a,b) { let z=0; for(;b;b>>=1){if(b&1)z^=a;a<<=1;if(a&8)a^=11;}return z; }
function profile(r) {
 const products=Array.from({length:1<<r.length},(_,s)=>r.reduce((v,x,i)=>s>>i&1?mul(v,x):v,1));
 const got=[];
 for(let a=0;a<8;a++)for(let b=0;b<8;b++){
   const T=x=>(x&1)^((x&2)?a:0)^((x&4)?b:0);
   if(products.every((p,s)=>T(p)===r.reduce((v,x,i)=>s>>i&1?mul(v,T(x)):v,1)))got.push(a+':'+b);
 }
 const expect=[2,4,6].map(a=>a+':'+mul(a,a)).sort(); // alpha, alpha^2, alpha^4.
 if(got.sort().join(';')!==expect.join(';'))throw Error(r+': '+got);
}
function visit(d, r=[], lo=2){ if(r.length===d){profile(r);return 1;}let n=0;for(let x=lo;x<8;x++)n+=visit(d,[...r,x],x);return n;}
const counts=[visit(3),visit(4)];
if(counts[0]!==56||counts[1]!==126) throw Error(counts);
console.log(counts);
