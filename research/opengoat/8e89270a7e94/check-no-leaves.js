function eligible(n,E){let out=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){let c=0;for(const [a,b] of E){const A=(a===u||a===v),B=(b===u||b===v);if(A===B)c++;}if(c<=1)out.push([u,v,c]);}return out;}
const rows=[];
for(let n=4;n<=12;n++){
 let count=0,max=0;
 const rest=Array.from({length:n-2},(_,i)=>i+2);
 function generate(i,j,s,t,inside){
   const E=[]; for(const x of rest) {const b=x===i?s:x===j?t:3; for(let u=0;u<2;u++)if(b>>u&1)E.push([u,x]);}
   if(i>=0)E.push([i,j]); if(inside)E.push([0,1]);
   const ans=eligible(n,E); if(!ans.some(([a,b])=>a===0&&b===1))throw Error("missing pinned pair");
   max=Math.max(max,ans.length);count++;
 }
 generate(-1,-1,3,3,false); generate(-1,-1,3,3,true);
 for(const i of rest)for(const j of rest)if(i<j)for(let s=1;s<=3;s++)for(let t=1;t<=3;t++)generate(i,j,s,t,false);
 if(n>=6&&max!==1)throw Error("uniqueness");
 rows.push({n,layouts:count,maxEligiblePairs:max});
}
console.log(JSON.stringify(rows));
