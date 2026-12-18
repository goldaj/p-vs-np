// Node: exhaustive small fixtures and exact BigInt radix checks.
{
function controlled(t){
 let G=[[]];const v=(...A)=>{G.push(A);return G.length-1};
 const copy=(z)=>v(v(z));
 function add(t,z){
  if(t===1)return;
  if(t%2===0){const u=copy(z),q=copy(u),r=copy(u); add(2,q);add(t/2,r);return;}
  const a=G.length; v(a+1,z);v(a);
  const c=copy(a+1),q=copy(c),r=copy(c);add(2,q);add((t-1)/2,r);
 }
 // Base size two must precede even recursion.
 return {G,add,v,copy};
}
function factory(t){
 const G=[[]],v=(...A)=>{G.push(A);return G.length-1},copy=z=>v(v(z));
 function pair(z){let a=G.length;v(a+1,z);v(a);return a+1;}
 function build(t,z){
  if(t===1)return;
  if(t===2){pair(z);return}
  if(t%2===0){const r=copy(z),a=copy(r),b=copy(r);build(2,a);build(t/2,b);return}
  const r=copy(pair(z)),a=copy(r),b=copy(r);build(2,a);build((t-1)/2,b);
 }
 build(t,0);return G;
}
const checks=[];
for(let t=1;t<=11;t++){
 let G=factory(t),ind=Array(G.length).fill(0);
 G.forEach(A=>A.forEach(v=>ind[v]++));
 if(Math.max(...ind)>2||G.some(A=>A.length>2))throw Error('degree');
 if(G.length>25)continue;
 let count=[0,0];
 for(let m=0;m<1<<G.length;m++){
  if(G.slice(1).every((A,j)=>!!(m>>(j+1)&1)===!A.some(v=>m>>v&1)))count[m&1]++;
 }
 if(count[0]!==t||count[1]!==1)throw Error(JSON.stringify({t,G,count}));
 checks.push([t,G.length,count]);
}
console.log(checks);
}

{
function graph(n,C) {
 const G=[],newv=(...out)=>{G.push(out);return G.length-1};
 const reads=Array.from({length:2*n},()=>[]);
 for(let i=0;i<2*n;i+=2){newv(i+1);newv(i)}
 C.forEach((B,i)=> B.forEach((p,j)=>reads[p].push([i,j])));
 const q=C.map(B=>Array(B.length));
 function split(p,A) {
  if(A.length===1){const [i,j]=A[0];q[i][j]=p;return;}
  let m=A.length>>1;
  for(let U of [A.slice(0,m),A.slice(m)])if(U.length){const a=newv(p);split(newv(a),U);}
 }
 for(let p=0;p<reads.length;p++)if(reads[p].length){let a=newv(p);split(newv(a),reads[p])}
 const gate=(A)=>{if(!A.length)return newv(newv());if(A.length===1)return A[0];let m=A.length>>1;return newv(newv(gate(A.slice(0,m)),gate(A.slice(m))));};
 for(let A of q){const k=gate(A),a=G.length;newv(a+1,k);newv(a+2);newv(a);}
 return G;
}
const fixtures=[
 [1,[]],[1,[[]]],[1,[[0]]],[1,[[1]]],[1,[[0,1]]],[1,[[0],[1]]],[2,[[0,2]]],[2,[[0],[2]]],[2,[[0],[0]]],[2,[[0,0,2]]]
];

function tree(t){if(t===1)return null;if(t===2)return [];if(t%2===0)return [tree(t-1)];let f=tree((t-1)/2);return f===null?[[]]:[[],f]}
const count=t=>t===null?1:1+t.reduce((a,x)=>a*count(x),1);
const size=t=>t===null?0:1+t.reduce((a,x)=>a+size(x),0);
let checked=0;
for(let m=2;m<=1024;m++){let a=tree(m-1);if(count(a)!==m-1||size(a)>3*Math.ceil(Math.log2(m)))throw Error('wrong tree');checked++;}
let comp=0;
for(let [n,C] of fixtures){
 const G=graph(n,C),H=Array(G.length).fill(0);
 G.forEach((A,i)=>A.forEach(v=>H[v]|=1<<i));
 let sat=0;
 for(let a=0;a<1<<n;a++)if(C.every(B=>B.some(p=>(a>>(p>>1)&1)===(1-(p&1)))))sat++;
 let h=Array(G.length+1).fill(0),aa=1<<G.length;
 for(let a=0;a<aa;a++)if(H.every((B,i)=>(a>>i&1)||(B&a)!==B)){let x=aa-1-a,c=0;while(x){x&=x-1;c++}h[c]++}
 let alt=h.reduce((A,c,j)=>A+(j%2?-c:c),0);if(alt!==sat)throw Error('wrong alternating sum');
 const mSat=2**n+1, t=BigInt(mSat-1);let encoded=h.reduce((A,c,j)=>A+BigInt(c)*t**BigInt(j),0n);
 if(encoded%BigInt(mSat)!==BigInt(sat))throw Error('wrong radix mod');
 const B=2n**BigInt(G.length)+1n;let encGeneral=h.reduce((A,c,j)=>A+BigInt(c)*B**BigInt(j),0n);for(let j=0;j<h.length;j++){if(encGeneral%B!==BigInt(h[j]))throw Error('wrong histogram');encGeneral/=B;}
 for(let m=2;m<=19;m++){let b=BigInt(count(tree(m-1)));let S=h.reduce((A,c,j)=>A+BigInt(c)*b**BigInt(j),0n);if(S%BigInt(m)!==BigInt(sat%m))throw Error('bad modulus');comp++;}
}
console.log({checked,comp});
}

{
function graph(n,C) {
 const G=[],newv=(...out)=>{G.push(out);return G.length-1};
 const reads=Array.from({length:2*n},()=>[]);
 for(let i=0;i<2*n;i+=2){newv(i+1);newv(i)}
 C.forEach((B,i)=> B.forEach((p,j)=>reads[p].push([i,j])));
 const q=C.map(B=>Array(B.length));
 function split(p,A) {
  if(A.length===1){const [i,j]=A[0];q[i][j]=p;return;}
  let m=A.length>>1;
  for(let U of [A.slice(0,m),A.slice(m)])if(U.length){const a=newv(p);split(newv(a),U);}
 }
 for(let p=0;p<reads.length;p++)if(reads[p].length){let a=newv(p);split(newv(a),reads[p])}
 const gate=(A)=>{if(!A.length)return newv(newv());if(A.length===1)return A[0];let m=A.length>>1;return newv(newv(gate(A.slice(0,m)),gate(A.slice(m))));};
 for(let A of q){const k=gate(A),a=G.length;newv(a+1,k);newv(a);}
 return G;
}
const fixtures=[
 [1,[]],[1,[[]]],[1,[[0]]],[1,[[1]]],[1,[[0,1]]],[1,[[0],[1]]],[2,[[0,2]]],[2,[[0],[2]]],[2,[[0],[0]]],[2,[[0,0,2]]]
];
let checks=0,large=0;
for(let [n,C] of fixtures){
 const G=graph(n,C);
 const H=Array(G.length).fill(0);
 if(G.length>29)throw Error('fixture too big');
 G.forEach((A,i)=>{if(A.length>2)throw Error('out');A.forEach(v=>H[v]|=1<<i)});
 if(H.some(b=>{let i=0;while(b){b&=b-1;i++}return i>2}))throw Error('in');
 let sat=0,weighted=0,kernels=0,horn=0;
 for(let a=0;a<1<<n;a++){let violations=C.filter(B=>!B.some(p=>(a>>(p>>1)&1)===(1-(p&1)))).length;if(!violations)sat++;weighted+=1<<violations;}
 if(G.length>22){large++;continue}
 for(let a=0;a<1<<G.length;a++){
  if(G.every((A,i)=>!!(a>>i&1)===!A.some(v=>a>>v&1)))kernels++;
  if(H.every((B,i)=>(a>>i&1)||(B&a)!==B))horn++;
 }
 if(kernels!==weighted||horn%2!==sat%2)throw Error(JSON.stringify({n,C,sat,kernels,horn}));
 checks++;
}
console.log({checks,degreeCheckedOnly:large});

}