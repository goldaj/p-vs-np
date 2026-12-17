// Node.js, no dependencies. AG(2,5) rectangle pairs through H:y=0.
const P=20,L=30,allP=(1<<P)-1,allL=(1<<L)-1;
const mod=x=>(x%5+5)%5;
const pt=i=>[i%5,(i/5|0)+1];
const masks=Array.from({length:P},(_,i)=>{
 const [x,y]=pt(i);let a=1<<(25+x);
 for(let m=0;m<5;m++)a|=1<<(m*5+mod(y-m*x));
 return a;
});
const forbidden=new Uint32Array(1<<P);
const card=new Uint8Array(1<<P);
const pc=x=>{let c=0;while(x){x&=x-1;c++;}return c};
const closure=new Map();
for(let s=1;s<=allP;s++){
 const low=s&-s,rest=s^low;
 let c=allL^(forbidden[s]=forbidden[rest]|masks[31-Math.clz32(low)]);
 card[s]=card[rest]+1;
 if(closure.has(c))continue;
 let a=0;
 for(let i=0;i<P;i++)if(!(masks[i]&c))a|=1<<i;
 closure.set(c,a);
}
const col=new Uint32Array(1<<P);
for(const [c,a] of closure){
 if(col[a]||!(c&1)||c!==(allL^forbidden[a]))throw Error('wrong closure');
 col[a]=c;
}
const countC=new Map([...closure.keys()].map(c=>[c,pc(c)]));
const pairs=new Map(), types=new Map();
const key=(a,b)=>a<b?a*2**P+b:b*2**P+a;
for(const a of closure.values()){
 const c=col[a], first=card[a]*(countC.get(c)-1), base=allP^a;
 for(let s=a;;s=(s-1)&a){
   const b=base|s,d=col[b];
   if(b>a&&d&&first+card[b]*(countC.get(d)-1)-card[s]*(pc(c&d)-1)===48){
      pairs.set(key(a,b),[a,b]);
      const k=[[card[a],countC.get(c)],[card[b],countC.get(d)]].sort().map(x=>x.join('x')).join('+');
      types.set(k,1+(types.get(k)||0));
   }
   if(s===0)break;
 }
}
const maps=[];
for(let a=1;a<5;a++)for(let d=1;d<5;d++)for(let b=0;b<5;b++)for(let c=0;c<5;c++){
 maps.push(Array.from({length:P},(_,i)=>{
   const [x,y]=pt(i);return 1<<(5*(mod(d*y)-1)+mod(a*x+b*y+c));
 }));
}
const translate=(a,m)=>{let r=0;for(;a;a&=a-1)r|=m[31-Math.clz32(a&-a)];return r;};
const seen=new Set(),orbits=[];
for(const [k,[a,b]] of [...pairs].sort((x,y)=>x[0]-y[0])){
 if(seen.has(k))continue;
 const orb=new Set(maps.map(m=>key(translate(a,m),translate(b,m))));
 if(maps.length%orb.size)throw Error('not group orbit');
 for(const v of orb){if(!pairs.has(v)||seen.has(v))throw Error('bad orbit');seen.add(v);}
 orbits.push({size:orb.size,rows:[a,b],columns:[col[a],col[b]],dimensions:[[card[a],pc(col[a])],[card[b],pc(col[b])]]});
}
if(seen.size!==pairs.size)throw Error('uncovered pair');
console.log(JSON.stringify({maximal:closure.size,pairs:pairs.size,types:Object.fromEntries(types),orbits},null,2));
