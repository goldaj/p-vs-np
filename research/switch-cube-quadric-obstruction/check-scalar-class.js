function factors(q,a,m,chi){
 const P=[];for(let x=1;x<q;x++)for(let y=1;y<q;y++)P.push([x,y]);
 const good=(x,y)=>{const t=a(a(1,x),y);return chi(a(m(t,t),m(m(a(a(1,1),a(1,1)),aNeg),m(x,y))))===-1;};
 const neg=Array.from({length:q},(_,i)=>i).find(i=>a(i,1)===0),aNeg=neg;
 const base=P.filter(([x,y])=>good(x,y));let mn=Infinity;
 for(const [u,v] of P)if(u!==1||v!==1)mn=Math.min(mn,base.reduce((j,[x,y])=>j+good(m(x,u),m(y,v)),0));
 return {q,points:P.length,base:base.length,minimum:mn};
}
for(const p of [3,5,7,11,13,17,19]){
 const pos=new Set(Array.from({length:p-1},(_,i)=>(i+1)**2%p));console.log(factors(p,(x,y)=>(x+y)%p,(x,y)=>x*y%p,x=>!x?0:pos.has(x)?1:-1));
}
const add=(x,y)=>(x%3+y%3)%3+3*((x/3|0)+(y/3|0))%9,mul=(x,y)=>((x%3)*(y%3)+2*(x/3|0)*(y/3|0))%3+3*(((x%3)*(y/3|0)+(y%3)*(x/3|0))%3);
const sq=new Set(Array.from({length:8},(_,i)=>mul(i+1,i+1)));
console.log(factors(9,add,mul,x=>!x?0:sq.has(x)?1:-1));