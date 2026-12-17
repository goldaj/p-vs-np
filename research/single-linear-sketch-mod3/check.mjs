// node check.mjs -- enumerate all binary subspaces up to dimension six
function weight(v){let w=0;while(v){v&=v-1;w++}return w;}
let cases=0, fibers=0;
for(let n=1;n<=6;n++){
 const N=1<<n, seen=new Set([1n]), queue=[[0]];
 const maxima=new Map();
 for(let i=0;i<queue.length;i++){
  const K=queue[i],S=new Set(K),d=Math.log2(K.length);
  const a=K.reduce((m,x)=>m+(-1)**weight(x)*2**(n-weight(x)),0),b=N*K.length;
  const B=4**(d+1), A=3**(d+1)+1;
  if(a<0||a*B>A*b)throw Error('second moment bound');
  maxima.set(d,Math.max(a/b,maxima.get(d)??0));
  const un=new Set();let err=0;
  for(let x=0;x<N;x++)if(!un.has(x)){
   let yes=0;
   for(const v of K){const y=x^v;un.add(y);if(weight(y)%3===0)yes++;}
   err+=Math.min(yes,K.length-yes);fibers++;
  }
  const totalYes=Array.from({length:N},(_,x)=>weight(x)%3===0?1:0).reduce((a,b)=>a+b,0);
  if(3*(totalYes-err)*b>4*a*N)throw Error('classifier bound');
  cases++;
  for(let v=1;v<N;v++)if(!S.has(v)){
   const U=[...K,...K.map(x=>x^v)];
   const key=U.reduce((q,x)=>q|(1n<<BigInt(x)),0n);
   if(!seen.has(key)){seen.add(key);queue.push(U);}
  }
 }
 for(const [d,m] of maxima){
  if(d<n&&m!==(3**(d+1)+1)/4**(d+1))throw Error('missing sharp witness');
 }
}
console.log(cases+' subspaces, '+fibers+' cosets');
