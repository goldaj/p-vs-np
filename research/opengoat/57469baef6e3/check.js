// Exhaust all 4×4 matrices over F2; terminals 0,1,2 on both shores.
function det(mat){let a=mat.map(r=>r.slice());for(let j=0;j<a.length;j++){let i=a.findIndex((r,k)=>k>=j&&r[j]);if(i<0)return 0;[a[i],a[j]]=[a[j],a[i]];for(let k=j+1;k<a.length;k++)if(a[k][j])a[k]=a[k].map((x,h)=>x^a[j][h]);}return 1}
function rank(mat){let a=mat.map(r=>r.slice()),k=0;for(let j=0;j<a[0].length;j++){let i=a.findIndex((r,h)=>h>=k&&r[j]);if(i<0)continue;[a[i],a[k]]=[a[k],a[i]];for(let l=k+1;l<a.length;l++)if(a[l][j])a[l]=a[l].map((x,h)=>x^a[k][h]);k++;}return k}
function dot(a,b){return a.reduce((s,x,i)=>s^(x&b[i]),0)}
const n=4,T=[0,1,2],D=T.flatMap(i=>T.filter(j=>i!==j).map(j=>[i,j]));
const hist=Array.from({length:5},()=>[0,0]),seen=new Set();
for(let x=0;x<2**16;x++){
 const a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>x>>>(i*n+j)&1));
 const q=n-rank(a),base=det(a),d1=D.reduce((s,[i,j])=>{a[i][j]^=1;const t=det(a);a[i][j]^=1;return s^t^base;},0);
 const d2=D.reduce((s,[i,j])=>s^det(a.filter((_,k)=>k!==i).map(r=>r.filter((_,k)=>k!==j))),0);
 if(d1!==d2||q>=2&&d1)throw Error('derivative');
 if(q===1){const vs=Array.from({length:15},(_,i)=>Array.from({length:4},(_,j)=>(i+1)>>>j&1));const r=vs.find(v=>a.every(row=>!dot(row,v))),l=vs.find(v=>a[0].every((_,j)=>!dot(a.map(row=>row[j]),v)));const crt=D.reduce((s,[i,j])=>s^(l[i]&r[j]),0);if(crt!==d1)throw Error('null vectors');if(crt)seen.add(l.slice(0,3).join('')+' '+r.slice(0,3).join(''));}
 hist[q][d1]++;
}
console.log(JSON.stringify({hist,pairs:seen.size}));