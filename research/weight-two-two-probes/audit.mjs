import assert from 'node:assert/strict';
const C=x=>x*(x-1)/2;
function counts(n,k,q,d) {
 const z=[n-k-q+d,k-d,q-d,d], a=[1,0,0,1];
 for(let i=0;i<4;i++){
  a[i]+=z[i]; a[3-i]+=z[i];
  for(let j=i;j<4;j++) {
   let v=i===j?C(z[i]):z[i]*z[j];
   a[i&j]+=v; a[i|j]+=v;
  }
 }
 assert.equal(a.reduce((x,y)=>x+y),n*n+n+2);
 return a;
}
function exact(n) {
 let best=Infinity,byWeight=[];
 for(let k=0;k<=n;k++){
  if(k===2)continue;
  let m0=Infinity,m1=Infinity;
  for(let q=0;q<=n;q++){
   if(q===2)continue;
   for(let d=Math.max(0,k+q-n);d<=Math.min(k,q);d++){
    if(q===k&&d===k)continue;
    let [a,b,c,e]=counts(n,k,q,d);
    m0=Math.min(m0,Math.max(a,c));
    m1=Math.min(m1,Math.max(b,e));
   }
  }
  let m=Math.max(m0,m1); best=Math.min(best,m);byWeight.push(m);
 }
 return {best,byWeight};
}
function formula(n){
 if(n===5)return 10;
 if(n===6)return 12;
 if(n%2===0)return Math.ceil((n*n+n+2)/4);
 const r=(n-1)/2;
 for(let b=1;b<r;b++)if(r*r%b===0&&b*(2*r+1)>=r*r)return (r+1)**2;
 return (r+1)**2+1;
}
for(let n=5;n<=100;n++){
 const e=exact(n);assert.equal(e.best,formula(n));
 if(n<=6)console.log(n,e);
}
console.log('All 96 values match, n=5 through 100.');
