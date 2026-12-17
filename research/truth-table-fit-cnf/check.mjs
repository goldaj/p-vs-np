// node check.mjs
const neg=x=>typeof x==='boolean'?!x:-x;
function encode(n,s,F,basis,free){
 const M=2**n;if(F.length!==M||F.some(x=>x!==0&&x!==1))throw Error('malformed table');
 let id=0;const cc=[],groups=[];const fresh=()=>++id;
 function add(...v){if(v.includes(true))return;
  const a=[...new Set(v.filter(x=>x!==false))];
  if(a.some(x=>a.includes(-x)))return;
  cc.push(a);
 }
 function one(v){groups.push(v);add(...v);
  for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)add(-v[i],-v[j]);
 }
 function tuples(k,values){return k===0?[[]]:values.flatMap(x=>tuples(k-1,values).map(y=>[x,...y]));}
 const wires=Array.from({length:n},(_,i)=>({f:r=>Boolean((r>>i)&1),on:true}));
 if(free)for(const v of [false,true])wires.push({f:_=>v,on:true});
 for(let j=0;j<s;j++){
  const live=fresh(),dead=fresh(),trace=Array.from({length:M},fresh), selectors=[dead];
  add(-dead,-live);add(dead,live);
  for(const [nPins,gate] of basis)for(const p of tuples(nPins,wires)){
   const x=fresh();selectors.push(x);
   for(const w of p)add(-x,w.on);
   for(let r=0;r<M;r++)for(let z=0;z<2**nPins;z++)
    add(-x,...p.map((w,k)=>((z>>k)&1)?neg(w.f(r)):w.f(r)),((gate>>z)&1)?trace[r]:-trace[r]);
  }
  one(selectors);wires.push({f:r=>trace[r],on:live});
 }
 const out=[];
 for(const w of wires){
  const k=fresh();out.push(k);add(-k,w.on);
  for(let r=0;r<M;r++)add(-k,F[r]?w.f(r):neg(w.f(r)));
 }
 one(out);
 return {cc,groups,id};
}
// Clause unit propagation, with semantic-selector priority for branching.
function satisfiable({cc,groups,id}){
 function search(A){
  for(;;){
   let changed=false,unknown=null;
   for(const c of cc){
    let u=0,num=0,yes=false;
    for(const l of c){
     const x=A[Math.abs(l)]*Math.sign(l);
     if(x===1){yes=true;break;}
     if(x===0){u=l;num++;}
    }
    if(yes)continue;
    if(num===0)return false;
    if(num===1){A[Math.abs(u)]=Math.sign(u);changed=true;}
    unknown=c;
   }
   if(changed)continue;
   if(unknown===null)return true;
   function attempt(v){
    const c=A.slice();c[Math.abs(v)]=Math.sign(v);return search(c);
   }
   for(const g of groups){
    if(g.some(i=>A[i]===1))continue;
    const free=g.filter(i=>A[i]===0);
    if(free.length)return free.some(attempt);
   }
   const v=unknown.find(l=>A[Math.abs(l)]===0);
   return attempt(v)||attempt(-v);
  }
 }
 return search(new Int8Array(id+1));
}
function enumerate(n,s,basis,free){
 const R=2**n, all=(1<<R)-1;
 let init=Array.from({length:n},(_,i)=>Array.from({length:R},(_,r)=>((r>>i)&1)<<r).reduce((a,b)=>a|b,0));
 if(free)init.push(0,all);
 const reachable=new Set(init);
 const walk=(W,left)=>{
  if(left===0)return;
  for(const [arity,tab] of basis){
   function extend(L){
    if(L.length<arity){for(const x of W)extend([...L,x]);return;}
    let f=0;
    for(let r=0;r<R;r++){
     let z=0;for(let j=0;j<L.length;j++)z|=((L[j]>>r)&1)<<j;
     f|=((tab>>z)&1)<<r;
    }
    reachable.add(f);
    if(!W.includes(f))walk([...W,f],left-1);
   }
   extend([]);
  }
 };
 walk(init,s);return reachable;
}
let tests=0;
const bases=[[[2,8],[2,14],[1,1]],Array.from({length:16},(_,i)=>[2,i]),[[0,0],[0,1],[1,1]],[]];
for(let n=0;n<3;n++)for(let s=0;s<3;s++)for(const free of [false,true])for(const B of bases){
 if(n===2&&s===2&&B.length===16)continue;
 const R=enumerate(n,s,B,free), rows=2**n;
 for(let f=0;f<2**rows;f++){
  const F=Array.from({length:rows},(_,i)=>(f>>i)&1);
  if(satisfiable(encode(n,s,F,B,free))!==R.has(f))throw Error(JSON.stringify({n,s,f,free,B}));
  tests++;
 }
}
console.log(tests+' CNFs agree with an independent at-most-s circuit enumeration');
