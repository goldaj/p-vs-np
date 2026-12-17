// Independent compact oracle of only the wide-rectangle classification.
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const P=(1<<25)-1,C=(1<<30)-1;
const bit=i=>1<<i, pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
const point=(x,y)=>x+5*y, mod=x=>(x+50)%5;
const support=j=>M.reduce((a,m,i)=>a|(m&j?0:bit(i)),0);
const J1=bit(3)|bit(4)|bit(28),J2=bit(0)|bit(1)|bit(2)|bit(28);
const S1=support(J1),S2=support(J2);
const residual=M.map((m,i)=>(C^m)&~((S1&bit(i)?J1:0)|(S2&bit(i)?J2:0)));
if(residual.map(pc).reduce((a,b)=>a+b)!==532)throw Error('base');
const valid=new Map;
function rec(k,start=0,S=0,F=0){
 if(!k){const j=C^F;if(!(j&bit(28))&&pc(j)>=12&&support(j)===S)valid.set(S,j);return;}
 for(let i=start;i<=25-k;i++)rec(k-1,i+1,S|bit(i),F|M[i]);
}
for(let k=1;k<=4;k++)rec(k);
const perms=[];
for(let d=1;d<5;d++)for(let restore=0;restore<2;restore++){
 perms.push(M.map((_,i)=>bit(point(restore?mod(2-i%5):i%5,mod(d*((i/5|0)-3)+3)))));
}
const move=(s,p)=>{let r=0;for(;s;s&=s-1)r|=p[31-Math.clz32(s&-s)];return r};
const seen=new Set(), reps=[], counts={};
for(const [s,j] of [...valid].sort((a,b)=>a[0]-b[0])){
 if(seen.has(s))continue;
 const orb=new Set(perms.map(p=>move(s,p)));
 for(const a of orb){if(!valid.has(a)||seen.has(a))throw Error('orbit');seen.add(a);}
 const rem=residual.map((r,i)=>(s&bit(i))?r&~j:r);
 reps.push({s,j,size:orb.size,remaining:rem.map(pc).reduce((a,b)=>a+b),rowResidual:rem});
 const key=pc(s)+'x'+pc(j), q=counts[key]??{orbits:0,rectangles:0,low:600,high:0};
 q.orbits++;q.rectangles+=orb.size;const n=reps.at(-1).remaining;q.low=Math.min(q.low,n);q.high=Math.max(q.high,n);counts[key]=q;
}
if(seen.size!==valid.size||valid.size!==5175||reps.length!==686)throw Error('count');
console.log(JSON.stringify({n:valid.size,orbits:reps.length,counts,reps}));

