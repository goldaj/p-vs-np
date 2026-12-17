// Exact finite-state certificate for the odd half-length cyclic width-four pin.
function bit(x,j){return (x>>j)&1;}
function swap(x){return ((x&1)<<1)|(x>>1);}
function id(a,b,c){return 16*a+4*b+c;}
function twist(x){return id(swap(x>>4),swap(x>>2&3),swap(x&3));}
function must(t){if(!t)throw Error('finite certificate failed');}
function verify(){
 const E=Array.from({length:64},()=>[]);
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){
  let forbidden=c===3&&d===3;
  for(let s=0;s<2;s++){
   if(!bit(b,s)&&bit(c,s)&&!bit(d,s)&&!bit(a,1-s))forbidden=true;
   if(!bit(d,s)&&!bit(b,1-s)&&bit(c,1-s)&&bit(d,1-s))forbidden=true;
  }
  if(!forbidden)E[id(a,b,c)].push(id(b,c,d));
 }
 for(let s=0;s<64;s++)for(const t of E[s])must(E[twist(s)].includes(twist(t)));
 function reach(s){
  const q=[s],seen=new Set(q);
  for(let i=0;i<q.length;i++)for(const v of E[q[i]])if(!seen.has(v)){q.push(v);seen.add(v);}
  return seen;
 }
 const R=E.map((_,s)=>reach(s)), done=new Set(), yes=[];
 for(let s=0;s<64;s++)if(!done.has(s)){
  const C=[...R[s]].filter(v=>R[v].has(s)).sort((a,b)=>a-b);
  for(const v of C)done.add(v);
  if(C.includes(twist(s))&&(C.length>1||E[s].includes(s)))yes.push(C);
 }
 must(JSON.stringify(yes)==JSON.stringify([[0],[4,8,18,33],[12,51]]));
 for(const C of [[0],[4,18,8,33],[12,51]]){
  const group=new Set(C);
  for(let i=0;i<C.length;i++){
   const out=E[C[i]].filter(v=>group.has(v));
   must(out.length===1&&out[0]===C[(i+1)%C.length]);
  }
 }
 must(twist(12)===12&&twist(51)===51&&twist(0)===0);
 return yes;
}
console.log(JSON.stringify(verify()));
