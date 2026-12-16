const pc=x=>{let k=0;for(;x;x&=x-1)k++;return k};
let checked=[];
function add(mode,L,C){
 const edges=[];let next=2;
 function path(u,v,n){while(n>1){edges.push([u,next]);u=next++;n--}edges.push([u,v]);}
 if(mode==='theta')for(let n of L)path(0,1,n);
 else {path(0,0,L[0]);path(1,1,L[1]);path(0,1,L[2]);}
 for(let n of C){const i=next++;path(i,i,n);}
 if(next!==10||new Set(edges.map(([a,b])=>Math.min(a,b)*10+Math.max(a,b))).size!==11)throw Error('wrong graph');
 const cols=[...Array.from({length:8},(_,i)=>1<<(i+2)),...edges.map(([a,b])=>(1<<a)|(1<<b))];
 const sig=s=>cols.reduce((z,c,j)=>z|((pc(c&s)&1)<<j),0);
 const basis=Array.from({length:10},(_,i)=>sig(1<<i));
 const Q=[];
 for(let s=1;s<1024;s++)if(pc(s)>1){const z=sig(s),d=pc(z);if(d>=2&&d<=3&&basis.every(b=>pc(b&z)<=1))Q.push([z,d]);}
 const extra=cols.map(()=>0), chosen=[];
 let best=0;
 function dfs(i,e){if(e>best)best=e;if(e+3*(Q.length-i)<=best)return;
 for(let j=i;j<Q.length;j++){let[z,d]=Q[j];if(chosen.some(b=>pc(b&z)>1)||extra.some((v,c)=>z>>c&1&&v>=3-pc(cols[c])))continue;
 for(let c=0;c<19;c++)extra[c]+=z>>c&1;chosen.push(z);dfs(j+1,e+d);chosen.pop();for(let c=0;c<19;c++)extra[c]-=z>>c&1;}}
 dfs(0,0);checked.push({mode,L,C,eligible:Q.length,best:30+best});
}
for(const C of [[],[3],[4],[5],[6],[7],[3,3],[3,4]]){let rem=11-C.reduce((a,b)=>a+b,0);
 for(let a=1;a<=rem;a++)for(let b=a;b<=rem;b++){const c=rem-a-b;if(c>=b&&b>=2)add('theta',[a,b,c],C);}
 for(let a=3;a<=rem;a++)for(let b=a;b<=rem;b++){const c=rem-a-b;if(c>=1)add('dumbbell',[a,b,c],C);}
}
console.log(JSON.stringify({checked:checked.length,peak:Math.max(...checked.map(x=>x.best)),byCycles:checked}));

