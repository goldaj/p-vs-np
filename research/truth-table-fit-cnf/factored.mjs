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
 function one(v){
  groups.push(v);add(...v);
  let pref=false;
  for(const z of v){
   add(neg(pref),-z);
   const p=fresh();
   add(-p,pref,z);add(neg(pref),p);add(-z,p);
   pref=p;
  }
 }
 const wires=Array.from({length:n},(_,i)=>({f:r=>Boolean(r>>i&1),on:true}));
 if(free)for(const v of [false,true])wires.push({f:_=>v,on:true});
 const A=Math.max(0,...basis.map(r=>r[0]));
 for(let j=0;j<s;j++){
  const live=fresh(),dead=fresh(),trace=Array.from({length:M},fresh),types=basis.map(fresh);
  one([dead,...types]);add(-dead,-live);add(dead,live);
  const pin=Array.from({length:A},()=>Array.from({length:M},fresh));
  for(let k=0;k<A;k++){
   const off=fresh(),pick=wires.map(fresh);
   one([off,...pick]);add(-dead,off);
   for(let z=0;z<basis.length;z++)add(-types[z],k<basis[z][0]?-off:off);
   for(let i=0;i<wires.length;i++){
    const w=wires[i],x=pick[i];add(-x,w.on);
    for(let r=0;r<M;r++){const d=w.f(r),p=pin[k][r];add(-x,neg(d),p);add(-x,d,-p);}
   }
  }
  for(let i=0;i<basis.length;i++){
   const [k,gate]=basis[i];
   for(let r=0;r<M;r++)for(let z=0;z<2**k;z++)
    add(-types[i],...Array.from({length:k},(_,j)=>(z>>j&1)?-pin[j][r]:pin[j][r]),(gate>>z&1)?trace[r]:-trace[r]);
  }
  wires.push({f:r=>trace[r],on:live});
 }
 const out=wires.map(fresh);one(out);
 for(let i=0;i<wires.length;i++){const w=wires[i],k=out[i];add(-k,w.on);for(let r=0;r<M;r++)add(-k,F[r]?w.f(r):neg(w.f(r)));}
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
