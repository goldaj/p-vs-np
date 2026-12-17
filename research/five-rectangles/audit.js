// Exact labeled enumeration. Node.js, no dependencies.
function pop(x){let n=0;for(;x;x&=x-1)n++;return n}
const R=[];for(let a=1;a<32;a++)for(let b=1;b<32;b++)if(pop(a)+pop(b)===6&&pop(a)<5&&pop(b)<5){
 let m=0;for(let i=0;i<5;i++)if(a>>i&1)m|=b<<(5*i);
 R.push({a,b,m});
}
const lines=Array.from({length:5},(_,i)=>31<<(5*i))
 .concat(Array.from({length:5},(_,i)=>0b0000100001000010000100001<<i));
const f=(u)=>lines.some(l=>(l&u)===l);
function seek(exact){
 const a=[];let nodes=0, complete=0;const byDepth=Array(6).fill(0);
 function dfs(start,u){
   nodes++;byDepth[a.length]++;
   if(a.length===5){let rows=0,cols=0;for(const x of a){rows|=x.a;cols|=x.b;}
     complete++;if(pop(u)!==16||pop(rows)!==4||pop(cols)!==4)throw Error(JSON.stringify({u,rows,cols,list:a}));return;
   }
   for(let i=start;i<R.length;i++){
     const x=R[i], v=u|x.m;
     if(f(v)||a.some(y=>[pop(x.m&~y.m),pop(y.m&~x.m)].some(z=>exact?z!==3:z<3)))continue;
     let ok=true; for(let j=0;j<a.length;j++)for(let k=j+1;k<a.length;k++){
       const y=a[j].m,z=a[k].m;
       if(!(x.m&~(y|z))||!(y&~(x.m|z))||!(z&~(x.m|y)))ok=false;
     }
     if(!ok)continue;
     a.push(x);dfs(i+1,v);a.pop();
   }
 }
 dfs(0,0);
 return {exact,nodes,complete,byDepth};
}
console.log(JSON.stringify([seek(false),seek(true)]));
