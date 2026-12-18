// Node: exhaustive finite validation of the parsimonious gadget.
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
let checks=0,large=0;
for(let [n,C] of fixtures){
 const G=graph(n,C);
 const H=Array(G.length).fill(0);
 if(G.length>29)throw Error('fixture too big');
 G.forEach((A,i)=>{if(A.length>2)throw Error('out');A.forEach(v=>H[v]|=1<<i)});
 if(H.some(b=>{let i=0;while(b){b&=b-1;i++}return i>2}))throw Error('in');
 let sat=0,kernels=0,horn=0;
 for(let a=0;a<1<<n;a++)if(C.every(B=>B.some(p=>(a>>(p>>1)&1)===(1-(p&1)))))sat++;
 if(G.length>22){large++;continue}
 for(let a=0;a<1<<G.length;a++){
  if(G.every((A,i)=>!!(a>>i&1)===!A.some(v=>a>>v&1)))kernels++;
  if(H.every((B,i)=>(a>>i&1)||(B&a)!==B))horn++;
 }
 if(kernels!==sat||horn%2!==sat%2)throw Error(JSON.stringify({n,C,sat,kernels,horn}));
 checks++;
}
console.log({checks,degreeCheckedOnly:large});
