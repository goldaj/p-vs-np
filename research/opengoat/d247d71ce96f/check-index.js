// Verify explicit identity submatrices of every answer indicator for small block products.
function prod(ns){return ns.reduce((a,m)=>a.flatMap(t=>Array.from({length:m},(_,i)=>[...t,i])),[[]]);}
for(const sizes of [[1],[2],[3],[5],[1,1],[2,3],[2,1,3],[3,4,5]]){
 const idx=prod(sizes), answers=prod(sizes.map(()=>2));
 for(const a of answers)for(const j of idx){
   const data=sizes.map((m,b)=>Array.from({length:m},(_,i)=>i===j[b]?a[b]:1-a[b]));
   for(const i of idx){
     const ans=i.map((x,b)=>data[b][x]);
     if((String(ans)===String(a))!==(String(i)===String(j)))throw Error([sizes,a,j,i]);
   }
 }
 console.log({sizes,rows:idx.length,outputs:answers.length,checked:answers.length*idx.length**2});
}