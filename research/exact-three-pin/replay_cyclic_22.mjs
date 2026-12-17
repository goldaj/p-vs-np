const cases={22:[44,0,[]]};
const runNs=process.argv.slice(2).length?process.argv.slice(2).map(Number):Object.keys(cases).map(Number);
for(const n of runNs){
 const [cap,expected,witness]=cases[n],L=1<<n,M=L-1;
 const rot=m=>((m<<1)&M)|(m>>(n-1));
 const representatives=new Int32Array(L);representatives.fill(-1);let count=0;
 for(let w=1;w<L;w++)if(representatives[w]<0){let a=w;do{representatives[a]=count;a=rot(a)}while(a!==w);count++;}
 const words=Math.ceil(count/32), tail=(count%32?2**(count%32)-1:0xffffffff)>>>0;
 const orbits=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){
  const support=(1<<i)|(1<<j)|(1<<k)|(1<<l);
  for(let ones=support;ones;ones=(ones-1)&support){
   let a=rot(support),b=rot(ones),cost=1,bad=false;
   while(a!==support||b!==ones){if(a<support||a===support&&b<ones){bad=true;break}a=rot(a);b=rot(b);cost++;}
   if(bad)continue;
   const hit=new Uint32Array(words), free=M^support;
   for(let z=free;;z=(z-1)&free){const t=representatives[z|ones];hit[t>>>5]|=1<<(t&31);if(!z)break;}
   orbits.push({support,ones,cost,hit,isAll:ones===support});
  }
 }
 const full=orbits.filter(x=>x.cost===n), single=full.filter(x=>!(x.ones&(x.ones-1))), short=orbits.filter(x=>x.cost<n);
 function* subsets(left,i=0,path=[]){yield path;for(let j=i;j<short.length;j++)if(short[j].cost<=left)yield*subsets(left-short[j].cost,j+1,[...path,short[j]]);}
 for (const budget of [44,55]) {
 const withoutFull=[...subsets(budget-n)].filter(t=>t.some(x=>x.isAll));
 const withFull=[...subsets(budget-2*n)];
 let tested=0,found=[];
 function covers(s,list){tested++;for(let j=0;j<words;j++){let v=s.hit[j];for(const x of list)v|=x.hit[j];if((v>>>0)!==(j===words-1?tail:0xffffffff))return false;}return true;}
 loop:for(const s of single){
  for(const a of withoutFull)if(covers(s,a)){found=[s,...a];break loop;}
  for(const t of full)if(s!==t)for(const a of withFull)if((t.isAll||a.some(x=>x.isAll))&&covers(s,[t,...a])){found=[s,t,...a];break loop;}
 }
 const witness=found.map(x=>[x.support,x.ones,x.cost]);
 if(witness.length){
  const cubes=new Set;
  for(const [x,y] of witness){let a=x,b=y;do{cubes.add(a*L+b);a=rot(a);b=rot(b)}while(a!==x||b!==y);}
  const masks=[...cubes].map(z=>[Math.floor(z/L),z%L]);
  if(masks.some(([a,b])=>b===0))throw Error('wrong witness');
  for(let w=1;w<L;w++)if(!masks.some(([a,b])=>(w&a)===b))throw Error('missing nonzero');
 }
 console.log(JSON.stringify({n,budget,nonzeroNecklaces:count,orbits:orbits.length,tested,witness}));
 }
}
