// Exhaust all 3 x 3 bipartite graphs with up to 3 induced-matching colors.
let valid=0,withCycles=0, three=0;
for(let mask=0;mask<4**9;mask++){
 const a=Array.from({length:9},(_,i)=>(mask>>(2*i))&3), e=[];
 for(let i=0;i<9;i++)if(a[i])e.push([Math.floor(i/3),i%3,a[i]]);
 if(e.some(([x,y,c],i)=>e.slice(i+1).some(([p,q,d])=>c===d&&(x===p||y===q||a[3*x+q]||a[3*p+y]))))continue;
 valid++;
 const pot=Array(6).fill(null),zero=()=>[0,0,0];
 let components=0, cycle=false;
 const cycles=e.length;
 for(let i=0;i<6;i++)if(!pot[i]){
  components++;pot[i]=zero();const todo=[i];
  while(todo.length){const v=todo.pop();
   for(const [x,y,c] of e){if(v!==x&&v!==y+3)continue;
     const w=v===x?y+3:x, h=[...pot[v]];h[c-1]+=v===x?1:-1;
     if(!pot[w]){pot[w]=h;todo.push(w)}else if(h.some((z,k)=>z!==pot[w][k]))throw Error("nonzero color circulation");
   }
  }
 }
 if(cycles>6-components)withCycles++;
 if(new Set(e.map(x=>x[2])).size===3)three++;
}
console.log(JSON.stringify({assignments:4**9,valid,withCycles,exactlyThree:three}));