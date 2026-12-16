import assert from 'node:assert/strict';
const records=(h,p='')=>h===0?[]:[
  ...[0,1].flatMap(a=>[0,1].map(b=>({k:'H',a,b,stop:p}))),
  ...records(h-1,p+'0').map(r=>({k:'L',r,stop:r.stop})),
  ...records(h-1,p+'1').flatMap(r=>[0,1].map(a=>({k:'R',r,a,stop:r.stop})))
];
function run(h,G,leaves,rs){
 const at=p=>(leaves>>parseInt(p,2))&1;
 const least=(x,y)=>G.findIndex(([a,b])=>a===x&&b===y);
 const complete=(x,p,n)=>n===0?x===at(p):least(...G[x])===x&&complete(G[x][0],p+'0',n-1)&&complete(G[x][1],p+'1',n-1);
 const valid=(r,p,n)=>r.k==='H'?least(r.a,r.b)===-1&&complete(r.a,p+'0',n-1)&&complete(r.b,p+'1',n-1):r.k==='L'?valid(r.r,p+'0',n-1):complete(r.a,p+'0',n-1)&&valid(r.r,p+'1',n-1);
 const vs=rs.map(r=>valid(r,'',h));
 let runs=0,unequal=0;
 for(let i=0;i<rs.length;i++)for(let j=i+1;j<rs.length;j++){
  if(rs[i].stop===rs[j].stop)continue;
  let q=0,l=0,bad=0;
  const expand=x=>(q++,G[x]);
  const dual=(x,y,p,n)=>{
   if(n===0){l++;return x===at(p);}
   const z=expand(x),w=expand(y),b=z[0]!==w[0]?0:z[1]!==w[1]?1:-1;
   return b<0?x<y:dual(z[b],w[b],p+b,n-1);
  };
  const mix=(x,r,p,n)=>{
   const z=expand(x);
   if(r.k==='H'){const w=[r.a,r.b], b=z[0]!==w[0]?0:z[1]!==w[1]?1:-1;
    return b<0||dual(z[b],w[b],p+b,n-1);}
   const b=r.k==='L'?0:1;return mix(z[b],r.r,p+b,n-1);
  };
  let x=rs[i],y=rs[j],p='',n=h;
  const rank={L:0,R:1,H:2};
  while(x.k===y.k){assert.notEqual(x.k,'H');if(x.k==='R'&&x.a!==y.a)bad++;p+=x.k==='L'?'0':'1';n--;x=x.r;y=y.r;}
  const first=rank[x.k]<rank[y.k],s=first?x:y,t=first?y:x;
  const b=s.k==='L'?0:1;
  const next=t.k==='H'?[t.a,t.b][b]:t.a;
  const firstWins=!mix(next,s.r,p+b,n-1);
  assert(q<=2*(h-1)-s.stop.length-p.length);
  assert(l<=1);
  if(vs[i]||vs[j])assert(firstWins===first?vs[i]:vs[j]);
  runs++;if(bad)unequal++;
 }
 return [runs,unequal];
}
let checked=0,unequal=0;
for(let h=2;h<=3;h++){
 const rs=records(h);
 for(let g=0;g<16;g++)for(let f=0;f<1<<(1<<h);f++){
  const G=[[(g>>0)&1,(g>>1)&1],[(g>>2)&1,(g>>3)&1]];
  const cf=run(h,G,f,rs);checked+=cf[0];unequal+=cf[1];
 }
}
console.log({checked,unequal});