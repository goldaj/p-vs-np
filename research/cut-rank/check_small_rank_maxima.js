function check(r) {
const N=(1<<r)-1;
const wt=x=>{let z=0;for(;x;x&=x-1)z++;return z};
const dp=(a,b)=>wt(a&b)&1;
function rk(a){let b=Array(r).fill(0),d=0;for(let x of a)while(x){let j=Math.floor(Math.log2(x));if(b[j])x^=b[j];else{b[j]=x;d++;break;}}return d}
const base=Array.from({length:r},(_,j)=>1<<j),extra=Array.from({length:N},(_,i)=>i+1).filter(x=>!base.includes(x));
let best=-1,witness=null,rows=0,terminal=0,nodes=0;
for(let mask=0;mask<2**extra.length;mask++){
 const R=base.concat(extra.filter((_,i)=>mask>>i&1));rows++;
 const colTypes=[];
 for(let b=1;b<=N;b++){
   let nb=R.map((a,i)=>dp(a,b)?i:-1).filter(i=>i>=0);
   if(nb.length<1||nb.length>3)continue;
   colTypes.push({b,nb,deg:nb.length});
 }
 const C=[],rowDeg=new Uint8Array(N), intersection=new Uint8Array(N*N);
 function dfs(k,E){
   nodes++;
   if(k===colTypes.length){
      if(rk(C.map(c=>c.b))<r)return;
      terminal++;
      let bonus=0;
      const seen=new Set();
      for(const c of C){
        if(c.deg===1)seen.add(c.nb[0]);
        else if(c.nb.some(a=>rowDeg[a]===1))bonus+=3-c.deg;
      }
      for(const a of seen)bonus+=3-rowDeg[a];
      if(E+bonus>best){best=E+bonus;witness={R:R.slice(),C:C.map(c=>c.b),E,bonus};}
      return;
   }
   dfs(k+1,E);
   const c=colTypes[k],nb=c.nb;
   if(nb.some(a=>rowDeg[a]===3))return;
   for(let i=0;i<nb.length;i++)for(let j=i+1;j<nb.length;j++)if(intersection[nb[i]*N+nb[j]])return;
   for(const a of nb)rowDeg[a]++;
   for(let i=0;i<nb.length;i++)for(let j=i+1;j<nb.length;j++)intersection[nb[i]*N+nb[j]]=1;
   C.push(c);dfs(k+1,E+c.deg);C.pop();
   for(const a of nb)rowDeg[a]--;
   for(let i=0;i<nb.length;i++)for(let j=i+1;j<nb.length;j++)intersection[nb[i]*N+nb[j]]=0;
 }
 dfs(0,0);
}
return {r,best,rows,terminal,nodes,witness};
}
for (const r of [2,3,4]) console.log(JSON.stringify(check(r)));
