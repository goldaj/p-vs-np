const x=Array.from({length:8},(_,i)=>[i&1,(i>>1)&1,(i>>2)&1]);
const h=x.map(([a,b,c])=>((a*b*c+a)%2)?-1:1);
const S=h.reduce((a,b)=>a+b,0), scaled=h.map(v=>S-6*v);
if(S!==2 || scaled.filter(v=>v===8).length!==3 || scaled.filter(v=>v===-4).length!==5)
  throw new Error('one-block inverse mismatch');
for(let k=1n;k<=100n;k++){
  if(5n*k*3n**(k-1n)<2n**k-1n) throw new Error('not enough negative entries');
}
console.log({sum:S,inverseNumeratorsOver12:scaled,checkedTensorIndices:100});
