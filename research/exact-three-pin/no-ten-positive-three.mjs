const N=7,all=127;
const masks=Array.from({length:128},(_,x)=>x),bits=masks.map(x=>masks.slice(0,7).filter(i=>(x>>i)&1));
const trip=masks.filter(x=>bits[x].length===3);
const pairs=masks.filter(x=>bits[x].length===2);
const opts=Array.from({length:N},(_,i)=>pairs.filter(x=>!(x>>i&1)));
const O=new Int16Array(N),D=new Int8Array(N);
O[0]=6;D[1]=D[2]=1;
let visited=0, graphs=0, accepted=null, triangleCut=0, capacityCut=0;
function solve(){
 graphs++;
 let room=Array.from(D,x=>4-x);
 let F=[];
 for(const T of trip){
  if(bits[T].every(i=>O[i]&T)){
   if(F.length===3)return void triangleCut++;
   F.push(T);
   for(const i of bits[T])if(--room[i]<0)return void capacityCut++;
  }
 }
 const remaining=[];
 for(const T of masks){
  if(bits[T].length<4||F.some(U=>(T&U)===U)||remaining.some(U=>(T&U)===U))continue;
  if(bits[T].every(i=>O[i]&T))remaining.push(T);
 }
 const done=(A,remain)=>{
  if(A.length===3)return remain.length===0?A:null;
  let avail=trip.filter(U=>!A.includes(U)&&bits[U].every(i=>room[i]>0));
  if(remain.length){const T=remain[0];avail=avail.filter(U=>(T&U)===U)}
  for(const U of avail){
   for(const i of bits[U])room[i]--;
   const r=done([...A,U],remain.filter(T=>(T&U)!==U));
   for(const i of bits[U])room[i]++;
   if(r)return r;
  }return null;
 }
 const r=done(F,remaining);if(r)accepted={O:[...O],D:[...D],extras:r};
}
function go(i){
 if(accepted)return;
 visited++;
 if(i===N){solve();return}
 for(const T of opts[i]){
  let L=bits[T];if(L.some(j=>D[j]===4||(j<i&&(O[j]>>i&1))))continue;
  O[i]=T;for(const j of L)D[j]++;
  go(i+1);for(const j of L)D[j]--;if(accepted)return;
 }
}
go(1);
console.log(JSON.stringify({visited,graphs,triangleCut,capacityCut,accepted}));
if(accepted)throw Error('unexpected cover');