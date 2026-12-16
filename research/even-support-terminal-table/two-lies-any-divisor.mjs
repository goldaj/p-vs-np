function fails(n,d){
 function err(w,l,k){const v=w.slice(1,d+1).reduce((a,b)=>a+b,0);if(v+l>2)return false;if(!k)return true;
 return w.every((x,i)=>i>0&&x===w[i-1]||[1,-1].some(z=>{let u=w.slice();u[i]+=z;u.sort((a,b)=>a-b);return err(u,l+Number(z<0),k-1)}))}
 return err([-1,...Array(d).fill(0),...Array(n-d-1).fill(1)],1,3)
}
let tested=0;
for(let d=3;d<20;d++)for(let n=2*d;n<=d+20;n++){if(!fails(n,d))throw Error([n,d]);tested++}
if(!fails(40,20))throw Error('coupling-bound');tested++;
console.log(tested);