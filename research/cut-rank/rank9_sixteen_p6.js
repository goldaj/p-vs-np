const pop=new Uint8Array(1<<16);for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);
const N=9, roots=[0,1,2], common=[8,16,32,64,128,256], cut=new Uint16Array(512), outcomes=[];
for(const [kind,x] of [['deficit',0],['deficit',3],['triple',7],['triple',11],['triple',25],['triple',56]]){
 const d=Array.from({length:9},(_,i)=>i<3?3:2), C=common.slice();
 if(kind==='deficit')d[x]--;else{C.push(x);for(let i=0;i<N;i++)d[i]-=x>>i&1;}
 let graphs=0,steps=0,max=0,candidate=null,stopped=false,totalBasis;
 function evalone(){
  if(++graphs>180000){stopped=true;return;}
  if(C.length!==16)throw Error('wrong count');
  const bm=Array.from({length:N},(_,i)=>C.reduce((z,c,j)=>z|(+!!(c>>i&1)<<j),0));
  let base=bm.reduce((z,b)=>z+pop[b],0);totalBasis=base;
  for(let m=1;m<512;m++){const bit=m&-m;cut[m]=cut[m^bit]^bm[31-Math.clz32(bit)];}
  let upper=base;
  for(let m=1;m<512;m++)if(pop[m]>1){
   const f=cut[m],d=pop[f];if(d<2||d>3)continue;
   if(bm.some(b=>pop[b&f]>1))continue;
   upper+=d;
  }
  if(upper>max){max=upper;candidate=C.slice();}
 }
 function gen(){
  if(stopped)return;steps++;
  let v=d.indexOf(Math.max(...d)),deg=d[v];
  if(deg<0)throw Error('negative degree');
  if(deg===0){evalone();return;}
  d[v]=0;const J=[];
  for(let j=0;j<N;j++)if(d[j]&&!(kind==='triple'&&(x>>v&1)&&(x>>j&1)))J.push(j);
  function choose(i,k){if(k===0){gen();return}if(J.length-i<k||stopped)return;
   for(let j=i;j<=J.length-k&&!stopped;j++){const u=J[j];d[u]--;C.push((1<<v)|(1<<u));choose(j+1,k-1);C.pop();d[u]++;}
  }choose(0,deg);d[v]=deg;
 }
 gen(); outcomes.push({kind,x,graphs,steps,max,base:totalBasis,candidate,stopped});
}
console.log(JSON.stringify(outcomes));
