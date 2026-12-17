// Node 20+: explicit binary-gate DAG and small exhaustive checks.
function build(m,T){
 const n=(m+1)*T,B=Math.ceil(Math.log2(2*T+1)),depth=Array(n+2).fill(0),gate=[];
 const zero=n,one=n+1;
 function op(k,x,y){const z=depth.length;depth.push(1+Math.max(depth[x],depth[y]??0));gate.push([k,x,y]);return z}
 const AND=(a,b)=>op('&',a,b), OR=(a,b)=>op('|',a,b), XOR=(a,b)=>op('^',a,b), NOT=a=>op('!',a,zero);
 function fa(a,b,c){const x=XOR(a,b);return [XOR(x,c),OR(AND(a,b),AND(x,c))]}
 function add(a,b,c=zero){const out=[];for(let i=0;i<B;i++){const [s,t]=fa(a[i],b[i],c);out.push(s);c=t}return out}
 function tally(g){
  let col=Array.from({length:B},(_,i)=>i?[]:Array.from({length:T},(_,j)=>g*T+j));
  while(Math.max(...col.map(x=>x.length))>5){
   const next=Array.from({length:B},()=>[]);
   for(let i=0;i<B;i++){const a=col[i];let j=0;
    for(;j+2<a.length;j+=3){const [s,t]=fa(a[j],a[j+1],a[j+2]);next[i].push(s);if(i+1<B)next[i+1].push(t)}
    next[i].push(...a.slice(j));
   }
   col=next;
  }
  for(let i=0;i<B;i++)while(col[i].length>2){const [a,b,c]=col[i].splice(0,3);const [s,t]=fa(a,b,c);col[i].push(s);if(i+1<B)col[i+1].push(t)}
  return add(col.map(x=>x[0]??zero),col.map(x=>x[1]??zero));
 }
 function reduce(a){if(a.length===0)return zero;if(a.length===1)return a[0];
  const h=a.length>>1;return OR(reduce(a.slice(0,h)),reduce(a.slice(h)))}
 function prefix(a){
  const len=2**Math.ceil(Math.log2(a.length));const tree=Array(2*len).fill(zero),ans=Array(a.length)
  for(let j=0;j<a.length;j++)tree[len+j]=a[j]
  for(let j=len-1;j>=1;j--)tree[j]=OR(tree[2*j],tree[2*j+1])
  function down(v,prior){if(v>=len){if(v-len<a.length)ans[v-len]=prior;return}
   down(2*v,prior);down(2*v+1,OR(prior,tree[2*v]));}
  down(1,zero);return ans
 }
 function decoder(bits){let a=[one];for(let j=bits.length-1;j>=0;j--){const b=bits[j],inv=NOT(b);a=a.flatMap(q=>[AND(q,inv),AND(q,b)])}return a}
 const X=Array.from({length:m+1},(_,i)=>tally(i)), C=Array.from({length:B},(_,i)=>((T+1)>>i)&1?one:zero);
 function difference(i){
  const inv=X[i].map(NOT),sum=[],carry=[zero];
  for(let j=0;j<B;j++){
   const [s,c]=fa(X[i+1][j],inv[j],C[j]);
   sum.push(s);if(j+1<B)carry.push(c);
  }
  return add(sum,carry);
 }
 const H=Array.from({length:m},(_,i)=>decoder(difference(i)).slice(0,2*T+1));
 const present=Array.from({length:2*T+1},(_,v)=>reduce(H.map(h=>h[v])));
 const after=prefix(present.toReversed()).reverse();
 const top=present.map((p,j)=>AND(p,NOT(after[j])));
 const hits=H.map(h=>reduce(h.map((b,j)=>AND(b,top[j]))));
 const prior=prefix(hits);
 const first=hits.map((h,i)=>AND(h,NOT(prior[i])));
 const K=Math.ceil(Math.log2(m)),P=2**K,tree=Array(2*P).fill(zero);
 first.forEach((v,i)=>tree[P+i]=v);
 for(let j=P-1;j>=1;j--)tree[j]=OR(tree[2*j],tree[2*j+1]);
 const out=Array.from({length:K},(_,k)=>{
  const w=2**k,nodes=[];
  for(let x=w;x<P;x+=2*w)nodes.push(tree[(P+x)/w]);
  return reduce(nodes);
 });
 return {gates:gate.length,depth:Math.max(...out.map(x=>depth[x])),eval(input){
   const a=[...input,0,1];
   for(const [k,x,y] of gate)a.push(k==='&'?(a[x]&a[y]):k==='|'?(a[x]|a[y]):k==='^'?(a[x]^a[y]):1^a[x]);
   return out.reduce((i,x,k)=>i|(a[x]<<k),0);
 }};
}
function expected(s){
 const a=s.slice(1).map((v,i)=>v-s[i]);return a.indexOf(Math.max(...a))
}
let checked=0;
for(const [m,T] of [[2,1],[2,2],[3,3],[4,4],[5,7],[9,17],[17,33]]){
 const c=build(m,T);
 if(c.gates>86*m*T||c.depth>32*Math.ceil(Math.log2(2*m*T)))throw Error('resource budget');
 let x=7654321;
 for(let j=0;j<((m+1)*T<=16?(1<<((m+1)*T)):200);j++){
  const z=Array.from({length:(m+1)*T},(_,i)=>{
   if((m+1)*T<=16)return(j>>i)&1;
   x=(1664525*x+1013904223)|0;return (x>>>26)&1
  });
  const a=Array.from({length:m+1},(_,i)=>z.slice(i*T,(i+1)*T).reduce((u,v)=>u+v,0));
  if(c.eval(z)!==expected(a))throw Error(JSON.stringify({m,T,a}));
  checked++;
 }
 console.log(JSON.stringify({m,T,gates:c.gates,depth:c.depth}));
}
console.log(JSON.stringify({checked}));
