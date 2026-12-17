// Node 20+. All 16 local Boolean tables are admissible candidates.
const I=9,J=15,S=6;
const dot=(m,n)=>{let o=0;for(let i=0;i<2;i++)for(let j=0;j<2;j++){
 let a=0;for(let k=0;k<2;k++)a^=((m>>(2*i+k))&(n>>(2*k+j)))&1;
 o|=a<<(2*i+j);
}return o;};
const mul=Array.from({length:16},(_,a)=>Array.from({length:16},(_,b)=>dot(a,b)));
const invertible=a=>(((a&1)*((a>>3)&1))^(((a>>1)&1)*((a>>2)&1)))===1;
const allowed=Array.from({length:16},(_,a)=>a).filter(a=>invertible(a)&&a!==I&&a!==S);
function check(seq){
 for(let i=0;i<seq.length;i++){
  let b=I;
  for(let j=1;j<seq.length;j++)b=mul[b][seq[(i+j)%seq.length]];
  const ab=mul[seq[i]][b], jb=mul[J][b];
  if((ab&9)!==9||(((jb&1)^((jb>>3)&1))!==1))return false;
 }
 return true;
}
for(let e=1;e<=5;e++){
 const a=Array(e).fill(0);let found=0;
 for(let z=0;z<16**e;z++){
  for(let j=0;j<e;j++)a[j]=(z>>(4*j))&15;
  const formula=a.every(x=>allowed.includes(x))&&a.reduce((r,x)=>mul[r][x],I)===I;
  if(formula!==check(a))throw Error(JSON.stringify({e,a}));
  if(formula)found++;
 }
 if(found!==(4**e+2*(-2)**e)/6)throw Error('count mismatch');
 console.log(JSON.stringify({e,found,checked:16**e}));
}
