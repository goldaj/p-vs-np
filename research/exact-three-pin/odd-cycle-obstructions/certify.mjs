import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a;
function checkLength(n) {
  let bits=20261217, reps=0, short=0, excluded=0, witnessCycles=0, maxWalks=0, arithmetic=0;
  let rng=()=>{bits=(Math.imul(bits,1664525)+1013904223)|0;return bits>>>0;};
  const units=Array.from({length:n-1},(_,i)=>i+1).filter(x=>gcd(x,n)===1);
  const key=D=>D[0]*n*n+D[1]*n+D[2];
  function canon(a) {
    let best=n**4;
    for(const v of a) {
      const [x,y,z,t]=a.map(i=>(i-v+n)%n).sort((a,b)=>a-b);
      best=Math.min(best,((x*n+y)*n+z)*n+t);
    }
    return best;
  }
  function shapes(s, allowed) {
    const r=new Set();
    for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let k=j+1;k<s.length;k++)for(let l=k+1;l<s.length;l++){
      const x=canon([s[i],s[j],s[k],s[l]]);
      if(allowed===null||allowed.has(x))r.add(x);
    }
    return r;
  }
  for(let a=1;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++) {
    const D=[a,b,c];
    if(units.some(u=>key(D.map(x=>u*x%n).sort((a,b)=>a-b))<key(D)))continue;
    reps++;
    if(D.some(i=>D.includes(n-i)||D.some(j=>D.includes((2*n-i-j)%n)))) {
      short++; excluded++;continue;
    }
    let A=null, walk=0;
    for(;walk<2500&&(A===null||A.size);walk++){
      let w=[0],idx,z=0;
      while(true) {
        z=(z+D[rng()%3])%n;
        idx=w.indexOf(z);
        if(idx>=0)break;
        w.push(z);
      }
      const s=w.slice(idx);
      assert(s.every((v,i)=>D.includes((s[(i+1)%s.length]-v+n)%n)));
      A=shapes(s,A);witnessCycles++;
    }
    if(A!==null&&A.size){
      const divisors=D.map(x=>gcd(n,x)).filter(g=>g>1);
      const viable=key=>{
        for(let i=0;i<4;i++){const pos=key%n;key=Math.floor(key/n);
          if(divisors.some(g=>pos%g!==0))return false;
        }
        return true;
      };
      A=new Set([...A].filter(viable));
      const fallback={"65":[[0,1,3,5,8,9,12,14,16,19,20,23,24,27,28,30,33,35,38,39,42,45,47,50,52,55,56,59,60,63],[0,2,5,6,7,9,11,13,16,18,20,23,26,29,30,33,34,35,37,39,41,43,45,48,49,50,53,54,55,58,60,63]],"67":[[0,2,4,5,6,9,10,13,16,18,21,22,25,26,28,31,32,35,36,39,40,43,45,46,49,50,53,56,59,60,61,63,65]]};
      if(D.join(',')==='1,2,3') for(const s of fallback[n]??[]){
        assert(s.every((v,i)=>D.includes((s[(i+1)%s.length]-v+n)%n)));
        A=shapes(s,A);
      }
      if(!A.size)arithmetic++;
    }
    if(A!==null&&!A.size){excluded++;maxWalks=Math.max(maxWalks,walk);}
  }
  assert.equal(excluded,reps);
  return {n,reps,short,excluded,witnessCycles,maxWalks,arithmetic};
}
for(const n of [9,15,21,25,27,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67])console.log(JSON.stringify(checkLength(n)));
