// Verify block factoring equals the upward DNF on and off the middle layer.
let s=39155;const rng=()=>{s=(Math.imul(s,1664525)+1013904223)|0;return(s>>>16)&1;};const pc=n=>{let k=0;for(;n;n&=n-1)k++;return k;};
let cases=0,points=0,ext=0;
for(const n of [4,6,8])for(let t=0;t<40;t++){
 const a=n/2,m=1<<a,yes=new Set();
 for(let x=0;x<(1<<n);x++)if(pc(x)===a&&rng())yes.add(x);
 const clauses=[];
 for(let r=0;r<=a;r++){
  const rows=Array.from({length:m},(_,x)=>x).filter(x=>pc(x)===r);
  const cols=Array.from({length:m},(_,x)=>x).filter(x=>pc(x)===a-r);
  const g=Math.max(1,Math.floor(Math.log2(cols.length)/2));
  for(let i=0;i<rows.length;i+=g){
   const l=rows.slice(i,i+g);
   for(const c of cols){const terms=l.filter(x=>yes.has(x|(c<<a))); if(terms.length)clauses.push([c,terms]);}
  }
 }
 for(let x=0;x<(1<<n);x++){
  const l=x&(m-1),h=x>>a;
  const f=clauses.some(([c,as])=>(c&h)===c&&as.some(v=>(v&l)===v));
  const truth=[...yes].some(v=>(v&x)===v);
  if(f!==truth)throw Error("group factorization");
  if(pc(x)===a)points++;else ext++;
 }
 cases++;
}
console.log(JSON.stringify({cases,points,ext}));
