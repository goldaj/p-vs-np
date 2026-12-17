// Node.js: no dependencies. Run as node verify_independent_edge_gauges.js.
const orders=[];
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++)for(let l=0;l<4;l++)
 if(new Set([i,j,k,l]).size===4) orders.push([i,j,k,l]);
const parity=x=>((x>>3)^(x>>2)^(x>>1)^x)&1;
const E=[1,2,4,6,8,9];
function test(p){
 const mod=x=>(x%p+p)%p;
 const rows=[[0,1],...Array.from({length:p},(_,i)=>[1,i])],mats=[];
 for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++)mats.push([rows[i],rows[j]]);
 let gauges=0,parityGauges=0,passing=0;
 for(const A of mats)for(const B of mats)for(const C of mats)for(const D of mats){
   const M=[A,B,C,D],T=[],P=[false,false];gauges++;
   for(let o=0;o<16;o++){
     let z=0;
     for(const e of E){let w=1;for(let j=0;j<4;j++)w*=M[j][o>>j&1][e>>j&1];z+=w;}
     T[o]=mod(z);if(T[o])P[parity(o)]=true;if(P[0]&&P[1])break;
   }
   if(P[0]===P[1])continue;
   parityGauges++;
   for(const perm of orders){
     const f=x=>T[perm.reduce((j,v,i)=>j|((x>>i&1)<<v),0)^(P[1]?1:0)];
     if(!mod(f(0)*f(15)-f(3)*f(12)+f(5)*f(10)-f(9)*f(6))){passing++;break;}
   }
 }
 return {p,gauges,parityGauges,passing};
}
const result=[2,3,5,7].map(test);
if(result.some((r,i)=>r.parityGauges!==1||r.passing!==0||r.gauges!==[81,1296,50625,614656][i]))throw new Error(JSON.stringify(result));
console.log(JSON.stringify(result));
