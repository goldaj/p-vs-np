// Exact all-mask verification for six inputs and four queries.
// Run with Node.js. Uses BigInt sets of 44 full one-gate functions.
const n=6, rows=1<<n, Q=14, q=4;
const all=(1n<<44n)-1n, bits=[], comp=[];
const pop=x=>{let s=0;for(;x;x&=x-1n)s++;return s;};
for(let row=0;row<rows;row++){
 const x=Array.from({length:n},(_,i)=>(row>>i)&1);
 let f=[0,1,...x,...x.map(v=>1-v)];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)f.push(x[i]&x[j],x[i]|x[j]);
 if(f.length!==44)throw Error('wrong family');
 bits.push(f.reduce((b,v,i)=>b|(BigInt(v)<<BigInt(i)),0n));
}
for(const v of bits)comp.push(all^v);
const successors=new BigUint64Array(rows**3);
function ix(a,b,c){return (a*rows+b)*rows+c;}
let good=0,bad=0;
for(let a=0;a<rows;a++)for(let b=a+1;b<rows;b++){
 const f2=[bits[a]&bits[b],bits[a]&comp[b],comp[a]&bits[b],comp[a]&comp[b]].filter(x=>pop(x)>Q);
 for(let c=b+1;c<rows;c++){
   const f3=f2.flatMap(x=>[x&bits[c],x&comp[c]]).filter(x=>pop(x)>Q);
   for(let d=c+1;d<rows;d++){
     if(f3.some(x=>pop(x&bits[d])>Q||pop(x&comp[d])>Q)){
       successors[ix(a,b,c)] |= 1n<<BigInt(d);bad++;
     }else good++;
   }
 }
}
const rowBit=Array.from({length:rows},(_,i)=>1n<<BigInt(i));
const suffix=Array.from({length:rows},(_,i)=> ((1n<<64n)-1n)^((1n<<BigInt(i+1))-1n));
const a=[];let visited=0,maxSize=0,nontrivial=0;
function check(){
 if(a.length>30)throw Error('projection mask needs BigInt');
 const proj=new Map();
 for(let i=0;i<44;i++){
   let p=0;const k=1n<<BigInt(i);
   for(let j=0;j<a.length;j++)if(bits[a[j]]&k)p|=1<<j;
   if(!proj.has(p))proj.set(p,k);
 }
 if(proj.size<=Q+q)return;
 nontrivial++;
 const allRepresentatives=[...proj.values()].reduce((s,x)=>s|x,0n);
 const memo=new Map;
 function passes(p,depth){
   const z=pop(p);if(z<=Q+depth)return true;if(depth===0)return false;
   const key=p*5n+BigInt(depth);if(memo.has(key))return memo.get(key);
   for(const j of a){const x=p&bits[j];if(x!==0n&&x!==p&&passes(x,depth-1)&&passes(p^x,depth-1)){memo.set(key,true);return true;}}
   memo.set(key,false);return false;
 }
 if(!passes(allRepresentatives,q))throw Error('counterexample: '+a+' '+proj.size);
}
function visit(avail, min){
 visited++; maxSize=Math.max(maxSize,a.length);
 if(a.length>=5)check();
 for(let d=min;d<rows;d++)if(avail&rowBit[d]){
    let m=avail&suffix[d];
    for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)m&=successors[ix(a[i],a[j],d)];
    a.push(d);visit(m,d+1);a.pop();
 }
}
visit((1n<<64n)-1n,0);
if(good!==594810||bad!==40566||visited!==372378||maxSize!==12||nontrivial!==96942)throw Error('certificate count mismatch');
console.log(JSON.stringify({good,bad,visited,maxSize,nontrivial}));
