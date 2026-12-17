"use strict";
function exact(M,N,k,l,r){
const m=M+k,n=N+l;const ps=Array.from({length:r},()=>Array.from({length:m+n},(_,i)=>i));
const row=Array(k).fill(-1),col=Array(l).fill(-1);let best=0;
function find(p,x){while(p[x]!==x)x=p[x];return x;}
function go(i,used,mx){if(used+m*n-i<=best)return;if(i===m*n){best=used;return;}
 const x=Math.floor(i/n),y=i%n;
 for(let c=0;c<Math.min(mx+1,r);c++){if(x<k&&row[x]>=0&&row[x]!==c||y<l&&col[y]>=0&&col[y]!==c)continue;
 const p=ps[c],a=find(p,x),b=find(p,m+y);if(a===b)continue;
 const rr=row[x],cc=col[y];if(x<k)row[x]=c;if(y<l)col[y]=c;
 p[a]=b;go(i+1,used+1,Math.max(mx,c+1));p[a]=a;
 if(x<k)row[x]=rr;if(y<l)col[y]=cc;}
 go(i+1,used,mx);}
go(0,0,0);return best;
}
let tests=0;
for(let m=1;m<=4;m++)for(let n=1;n<=4;n++)for(let k=0;k<m;k++)for(let l=0;l<=k&&l<n;l++)for(let r=1;r<=4;r++){
 const M=m-k,N=n-l;
 const c=M*N+N*k+M*l+l,t=k+l+r*(M+N-1),u=k+l+Math.min(l,r)*M+r*(N-1)+M*N;
 const x=exact(M,N,k,l,r);if(x!==Math.min(c,t,u))throw Error([m,n,k,l,r,x,c,t,u]);tests++;
}
console.log(JSON.stringify({tests}));
