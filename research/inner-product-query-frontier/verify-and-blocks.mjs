// Node: exact integer-scaled mixed-length tests.
function DP(n,w,M,D) {
 const S=(1n<<BigInt(3*n*w+2))*BigInt(D), C=M<<BigInt(3*n*w+2);
 const mem=new Map();
 let fail=null,checks=0;
 function choose(a,i,c,v){
  if(i===w)return v-c;
  let hi=-1n,remaining=a[i],vv=v,cc=c+BigInt(remaining)*((C*((1n<<BigInt(i+1))-1n))>>BigInt(i));
  for(let save=0;save<=remaining;save++){
   let x=choose(a,i+1,cc,vv);if(x>hi)hi=x;
   vv=vv*((1n<<BigInt(i+1))-2n)>>BigInt(i+1);cc-=((C*((1n<<BigInt(i+1))-1n))>>BigInt(i));
  }
  return hi;
 }
 function V(a) {
  let k=a.join(',');if(mem.has(k))return mem.get(k);
  let stop=S/2n;
  for(let t=1;t<=w;t++)for(let j=0;j<a[t-1];j++)stop=(stop*((1n<<BigInt(t))-2n))>>BigInt(t);
  let hi=stop;
  for(let j=0;j<w;j++)if(a[j]){
   let b=a.slice();--b[j];let x=V(b);
   if(j)b[j-1]++;
   let z=(x+V(b))/2n-C;
   if(z>hi)hi=z;
  }
  mem.set(k,hi);checks++;let cand=choose(a,0,0n,S/2n);if(hi!==cand&&!fail)fail={a,M:String(M),D:String(D),v:Number(hi)/Number(S),cand:Number(cand)/Number(S)};
  return hi;
 }
 let a=Array(w).fill(0);a[w-1]=n;V(a);
 return [fail,checks];
}
let first=null,N=0;
outer:for(let w=2;w<=6;w++)for(let n=1;n<=8;n++)for(let d=3;d<=120;d++){
 let [fail,c]=DP(n,w,1n,BigInt(d));
 if(fail){first={w,n,...fail};break outer}
 N+=c;
}
if(first)throw Error(JSON.stringify(first)); console.log({N,first});