// Finite independent checks of the approximate construction. Node.js.
function lists(n,k){
 const A=[], B=[], all=(1<<n)-1, m=n-k, span=1<<m, sig=all^(span-1);
 const sub=(mask,pattern,label)=>({mask,pattern,label});
 A.push(sub(all,0,1),sub(all,all,0));
 B.push(sub(all,0,1),sub(all,all,0));
 for(let j=0;j<m;j++){
  const mask=all^((1<<j)-1);
  A.push(sub(mask,1<<j,1),sub(mask,0,0));
  B.push(sub(mask,all&mask,1),sub(mask,(all^(1<<j))&mask,0));
 }
 const I=Array.from({length:(1<<k)-1},(_,i)=>i+1);
 for(const i of I){
  A.push(sub(sig,i*span,1),sub(sig,0,0));
  B.push(sub(sig,sig,1),sub(sig,(i-1)*span,0));
 }
 return [A,B];
}
const count=(n,a)=>{let x=a.mask,c=n;while(x){x&=x-1;c--;}return 1<<c;};
const pair=(n,a,b)=>((a.pattern^b.pattern)&a.mask&b.mask)?0:count(n,{mask:a.mask|b.mask});
const output=(s,x)=>s.find(g=>(x&g.mask)===g.pattern)?.label??0;
let tests=0,maxLength=0;
for(let n=2;n<=10;n++)for(let k=1;k<n;k++){
 const [A,B]=lists(n,k),N=1<<n, M=1<<(n-k);
 if(A.length!==B.length)throw Error('length');
 maxLength=Math.max(maxLength,A.length);
 for(let x=0;x<N;x++)if(output(A,x)!==+(x!==N-1)||output(B,x)!==+(x===0))throw Error('output');
 for(let i=0;i<A.length;i++){
   if(A[i].label!==B[i].label||count(n,A[i])!==count(n,B[i]))throw Error('marginal');
   for(let j=0;j<i;j++)if(Math.abs(pair(n,A[i],A[j])-pair(n,B[i],B[j]))>M)throw Error('pair');
 }
 tests++;
}
console.log(JSON.stringify({tests,maxLength}));
