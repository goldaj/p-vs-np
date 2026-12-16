import assert from 'node:assert/strict';
const enc=(xs)=>xs.flatMap((xs0,k)=>[...xs0].map(b=>2*k+Number(b)));
function parse(s,k){
 const out=Array(k).fill('');
 let prev=0;
 for(const a of s){
  const t=a>>1;
  if(!Number.isInteger(a)||a<0||t>=k||t<prev)return null;
  out[t]+=String(a&1); prev=t;
 }
 return out;
}
const fwd=s=>{const t=parse(s,3);return t===null?null:enc([t[0],t[1]+t[2]]);};
function rev(s,clock){
 const p=parse(s,2);
 if(p===null)return null;
 const [x,z]=p,m=clock(x.length);
 if(z.length<m)return null;
 return enc([x,z.slice(0,z.length-m),z.slice(z.length-m)]);
}
const words=n=>n===0?['']:words(n-1).flatMap(x=>[x+'0',x+'1']);
let checked=0;
const clock=n=>n*n+Number(n>0);
for(let n=0;n<=3;n++)for(const x of words(n))for(let k=0;k<=3;k++)for(const w of words(k)){
 let c=0,d=0;
 for(const r of words(clock(n))){
  const p=enc([x,w+r]),t=enc([x,w,r]);
  assert.deepEqual(fwd(t),p);
  assert.deepEqual(rev(p,clock),t);
  const a=parse(p,2),b=parse(t,3);
  const v=(x0,y0)=>Number((x0+y0).split('1').length%3===0);
  c+=v(a[0],a[1]);d+=v(b[0],b[1]+b[2]);checked++;
 }
 assert.equal(c,d);
}
assert.equal(rev([2,0],()=>0),null);
assert.equal(rev(enc(['0','1']),()=>2),null);
assert.equal(fwd([4,2]),null);
assert.equal(parse([6],3),null);
assert.deepEqual(rev(enc(['','101']),()=>0),enc(['','101','']));
console.log({checked});
