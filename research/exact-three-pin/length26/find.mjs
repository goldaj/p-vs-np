import fs from 'node:fs';
const n=26,L=1<<n,M=L-1, cap=52;
const rot=m=>((m<<1)&M)|(m>>(n-1));
const reps=new Set();
function probe(x){if(!x)return;let a=x,k=x;do{k=Math.min(k,a);a=rot(a)}while(a!==x);reps.add(k);}
for(let i=0;i<n;i++){
 let a=1<<i;probe(a);probe(M^a);
 for(let j=i+1;j<n;j++){let b=a|(1<<j);probe(b);probe(M^b);for(let z=j+1;z<n;z++){let c=b|(1<<z);probe(c);probe(M^c);}}
}
let rnd=20261217;
for(let i=0;i<2048;i++){rnd=(Math.imul(rnd,1664525)+1013904223)|0;probe((rnd>>>3)&M);}
probe(M);
const test=[...reps],len=Math.ceil(test.length/32), tail=(test.length%32?2**(test.length%32)-1:0xffffffff)>>>0;
const arr=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){
 const s=(1<<i)|(1<<j)|(1<<k)|(1<<l);
 for(let p=s;p;p=(p-1)&s){
  let x=rot(s),y=rot(p),count=1,bad=false;
  while(x!==s||y!==p){if(x<s||x===s&&y<p){bad=true;break;}x=rot(x);y=rot(y);count++;}
  if(bad)continue;
  const rr=[];x=s;y=p;do{rr.push([x,y]);x=rot(x);y=rot(y);}while(x!==s||y!==p);
  const hits=new Uint32Array(len);
  for(let i=0;i<test.length;i++){const w=test[i];if(rr.some(([a,b])=>(w&a)===b))hits[i>>>5]|=1<<(i&31);}
  arr.push({s,p,count,hits,all:p===s});
 }
}
const full=arr.filter(x=>x.count===n),single=full.filter(x=>!(x.p&(x.p-1))),short=arr.filter(x=>x.count<n);
function* subsets(left,i=0,path=[]){yield path;for(let j=i;j<short.length;j++)if(short[j].count<=left)yield*subsets(left-short[j].count,j+1,[...path,short[j]]);}
const onlyShort=[...subsets(cap-n)].filter(t=>t.some(x=>x.all)), withFull=[...subsets(cap-2*n)];
let tested=0,passed=0,firsts=[],survivors=[];
function covers(s,xs){tested++;for(let j=0;j<len;j++){let v=s.hits[j];for(const x of xs)v|=x.hits[j];if((v>>>0)!==(j===len-1?tail:0xffffffff))return false;}return true;}
for(const s of single){
 for(const a of onlyShort)if(covers(s,a)){passed++;survivors.push([s,...a].map(x=>[x.s,x.p,x.count]));if(firsts.length<3)firsts.push(survivors.at(-1));}
 for(const t of full)if(s!==t)for(const a of withFull)if((t.all||a.some(x=>x.all))&&covers(s,[t,...a])){passed++;survivors.push([s,t,...a].map(x=>[x.s,x.p,x.count]));if(firsts.length<3)firsts.push(survivors.at(-1));}
}
console.log(JSON.stringify({n,cap,testedActualNecklaces:test.length,arms:arr.length,tested,passed,firsts}));

fs.writeFileSync(process.argv[2] ?? 'n26_survivors.txt',survivors.map(xs=>[xs.length,...xs.flat()].join(' ')).join('\n')+'\n');
