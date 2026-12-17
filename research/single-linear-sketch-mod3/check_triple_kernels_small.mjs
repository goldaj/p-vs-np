function comb(n,k){
 const a=[];for(let s=0;s<(1<<n);s++){let c=0;for(let q=s;q;q&=q-1)c++;if(c===k)a.push(s);}return a
}
const P=comb(6,2), T=comb(6,3),Q=comb(6,4);let pairs=0,fills=0,maxCovered=0;
function evalSet(A){
 const need=T.filter(t=>A.every(p=>(p&t)!==p));if(need.length>6)return;
 const extra=T.filter(t=>!need.includes(t));pairs++;
 function augment(b,j){
  if(b.length==6){fills++;maxCovered=Math.max(maxCovered,Q.filter(x=>b.some(t=>(t&x)===t)).length);return;}
  for(let i=j;i<=extra.length-(6-b.length);i++)augment([...b,extra[i]],i+1);
 }
 augment(need,0)
}
function scan(A,j){
 if(A.length===5){evalSet(A);return}
 for(let i=j;i<=P.length-(5-A.length);i++)scan([...A,P[i]],i+1);
}
scan([],0);
if(pairs!==2697||fills!==129180||maxCovered!==14)throw Error([pairs,fills,maxCovered]);
const sizes=[];
for(let n=4;n<=10;n++){
 const g=Array.from({length:3},(_,i)=>Array(Math.floor(n/3)+(n%3>i?1:0)).fill(i)).flat();
 const B=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const m=[0,0,0];for(const i of [a,b,c])m[g[i]]++;
  if(!m.every(x=>x===1)&&!m.some((x,i)=>x===2&&m[(i+1)%3]===1))B.push((1<<a)|(1<<b)|(1<<c));
 }
 if(comb(n,4).some(s=>!B.some(b=>(b&s)===b)))throw Error(n);
 sizes.push(B.length);
}
if(String(sizes)!=="1,3,6,12,20,30,45")throw Error(sizes);
console.log({pairs,fills,maxCovered,sizes});
