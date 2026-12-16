const pc=x=>{let k=0;for(;x;x&=x-1)k++;return k};
const sites=[];for(let i=0;i<4;i++)for(let j=i;j<4;j++)sites.push([i,j]);
let cores=0, graphs=0, peak=0, optimistic=0, Qmax=0, bestWitness=null;
const mult=[], deg=[3,3,3,3], weights=Array.from({length:1024},(_,i)=>pc(i));
function test(edges){
 if(edges.length!==12)throw Error('wrong edges');
 const C=[16,32,64,128,256,512,...edges.map(([a,b])=>(1<<a)|(1<<b))];
 if(new Set(C).size!==18)throw Error('non-simple');
 graphs++;
 const basis=Array.from({length:10},(_,i)=>C.reduce((z,c,j)=>z|(+!!(c>>i&1)<<j),0));
 if(basis.some(b=>pc(b)!==3))throw Error('degrees');
 const Q=[];let total=30;
 for(let a=1;a<1024;a++)if(weights[a]>1){
  let s=0;for(let j=0;j<16;j++)s|=(weights[a&C[j]]&1)<<j;
  const d=pc(s);if(d>=2&&d<=3&&basis.every(b=>pc(b&s)<=1)){Q.push([s,d]);total+=d;}
 }
 Qmax=Math.max(Qmax,Q.length);optimistic=Math.max(optimistic,total);
 if(total<=peak)return;
 const extra=Array(18).fill(0), sel=[];
 function dfs(i,e){if(e>peak){peak=e;bestWitness={edges,chosen:sel.slice()};}
 if(e+3*(Q.length-i)<=peak)return;
 for(let j=i;j<Q.length;j++){let[z,d]=Q[j];if(sel.some(b=>pc(b&z)>1)||extra.some((v,c)=>z>>c&1&&v>=3-pc(C[c])))continue;
 for(let c=0;c<18;c++)extra[c]+=z>>c&1;sel.push(z);dfs(j+1,e+d);sel.pop();for(let c=0;c<18;c++)extra[c]-=z>>c&1;}}
 dfs(0,30);
}
function expand(core){
 const used=Array(core.length).fill(0);
 function complete(cyc){
  const edges=[];let next=4;
  function path(a,b,n){while(n--){edges.push([a,next]);a=next++;}edges.push([a,b]);}
  core.forEach(([a,b],i)=>path(a,b,used[i]));
  if(cyc===-1){for(let j=0;j<2;j++){let a=next++;path(a,a,2);}}else if(cyc){let a=next++;path(a,a,cyc-1);}
  if(next!==10)throw Error('wrong vertices');test(edges);
 }
 function place(i,left,cyc){
  if(i===core.length){if(left===0)complete(cyc);return;}
  const [a,b]=core[i];for(let n=(a===b?2:0);n<=left;n++){
   if(i&&core[i-1][0]===a&&core[i-1][1]===b&&(n<used[i-1]||n===0))continue;
   used[i]=n;place(i+1,left-n,cyc);
  }
 }
 for(const cyc of [0,3,4,5,6])place(0,6-cyc,cyc);place(0,0,-1);
}
function gen(i){if(i===sites.length){if(deg.some(x=>x))return;cores++;
 const c=[];for(let j=0;j<sites.length;j++)for(let n=0;n<mult[j];n++)c.push(sites[j]);expand(c);return;}
 const [a,b]=sites[i],lim=a===b?(deg[a]>>1):Math.min(deg[a],deg[b]);
 for(let v=0;v<=lim;v++){mult[i]=v;deg[a]-=v;deg[b]-=v;gen(i+1);deg[a]+=v;deg[b]+=v;}
}
gen(0);console.log(JSON.stringify({cores,graphs,peak,optimistic,Qmax,bestWitness}));

