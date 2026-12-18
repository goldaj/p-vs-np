// Node: exhaustive finite slice controls.
{
const p=(i)=>{let j=0;while(i){i&=i-1;j++}return j};
let checked=0;
for(let n=2;n<=5;n++)for(let w=0;w<=n;w++){
 let L=Array.from({length:1<<n},(_,v)=>v).filter(v=>p(v)===w);
 for(let m=0;m<1<<L.length;m++){
  let f=new Map(L.map((x,i)=>[x,m>>i&1]));
  let sym=(i,j)=>L.every(x=>f.get(x)===f.get((x>>i&1)===(x>>j&1)?x:x^(1<<i)^(1<<j)));
  let max=0;for(let i=0;i<n;i++)max=Math.max(max,Array.from({length:n},(_,j)=>j).filter(j=>sym(i,j)).length);
  let min=n;
  for(let Q=0;Q<1<<n;Q++){
   if(p(Q)>=min)continue;
   let u=new Map(),ok=true;
   for(let x of L){let v=f.get(x),b=x&Q;if(u.has(b)&&v!==u.get(b)){ok=false;break;}u.set(b,v)}
   if(ok)min=p(Q);
  }
  if(min!==n-max)throw Error(JSON.stringify({n,w,m,min,max}));
  checked++;
 }
}
console.log({checked});
}

{
function verify(b){
 const m=1<<b,N=b+m,W=N>>1, f=x=>x[b+x.slice(0,b).reduce((a,t,i)=>a+(t<<i),0)];
 let cases=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
  let model=null;
  for(let addr=0;addr<m&&!model;addr++){
   let x=Array(N).fill(-1);for(let z=0;z<b;z++)x[z]=addr>>z&1;
   let A=addr,B=addr;
   if(j<b){
    if(x[i]===x[j])continue;
    B=addr^(1<<i)^(1<<j);
    x[b+A]=0;x[b+B]=1;
   }else if(i>=b){
    if(addr!==i-b)continue;
    x[i]=0;x[j]=1;
   }else{
    B=addr^(1<<i);if(b+A===j||b+B===j)continue;
    x[j]=1-x[i]; x[b+A]=0;x[b+B]=1;
   }
   let left=W-x.filter(a=>a===1).length;
   if(left<0||left>x.filter(a=>a<0).length)continue;
   for(let z=0;z<N;z++)if(x[z]<0){x[z]=left>0?1:0;left-=x[z]}
   let y=x.slice();[y[i],y[j]]=[y[j],y[i]];
   if(f(x)!==f(y))model=[x,y];
  }
  if(!model)throw Error(JSON.stringify({b,i,j}));
  cases++;
 }
 return cases;
}
console.log([4,5,6].map(b=>[b,verify(b)]));
}