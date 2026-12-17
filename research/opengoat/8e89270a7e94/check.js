const expected=(n,g,ds)=>{
 const z=ds.indexOf(1),h=ds.indexOf(3),bit=i=>1<<i;
 const ans=new Map([[bit(z),[[0,z+1,0]]]]);
 const others=ds.map((_,i)=>i).filter(i=>i!==h&&i!==z);
 if(n===4)for(const i of others){const j=others.find(k=>k!==i);ans.set(bit(h)|bit(i),[[Math.min(z,j)+1,Math.max(z,j)+1,1]]);}
 if(n===5){const x=ds.findIndex((_,i)=>i!==h&&!g.some(([a,b])=>(a===i&&b===h)||(a===h&&b===i)));const B=g.filter(e=>e.includes(h)).map(e=>e[0]===h?e[1]:e[0]).filter(i=>i!==z).reduce((m,i)=>m|bit(i),0);ans.set(B,[[Math.min(h,x)+1,Math.max(h,x)+1,1]]);}
 return ans;
};
const totals={};
for(const n of [4,5,6]){
 const es=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)es.push([a,b]);
 let count=0,maxMasks=0;
 for(let q=0;q<1<<es.length;q++){
  const g=es.filter((_,k)=>q>>k&1);if(g.length!==n)continue;
  const ds=Array(n).fill(0);for(const [a,b] of g){ds[a]++;ds[b]++;}
  if(ds.includes(0)||ds.filter(d=>d===1).length!==1)continue;
  const full=(1<<n)-1,masks=[];
  for(let U=0;U<=full;U++){
   const H=[...g.map(([a,b])=>(1<<a)|(1<<b)),...ds.flatMap((_,i)=>U>>i&1?[]:[1<<i])];
   const F=[];
   for(let a=0;a<=n;a++)for(let b=a;b<=n;b++)for(const p of [0,1]){
    if(a===b&&!p)continue;
    const d=H.filter(e=>((a>0?(e>>(a-1))&1:0)^(b>0?(e>>(b-1))&1:0)^p)!==0).length;
    if(d<2)F.push([a,b,p]);
   }
   masks.push(F);
  }
  const want=expected(n,g,ds), mins=masks.flatMap((F,U)=>F.length&&!masks.some((V,j)=>V.length&&j!==U&&(U&j)===j)?[U]:[]);
  if(mins.length!==want.size||mins.some(U=>JSON.stringify(masks[U])!==JSON.stringify(want.get(U))))throw Error(JSON.stringify({g,mins,want:[...want]}));
  count++;maxMasks=Math.max(maxMasks,mins.length);
 }
 totals[n]={count,maxMasks};
}
console.log(JSON.stringify(totals));
