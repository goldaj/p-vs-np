function C(n,r){if(r<0||r>n)return 0n;let x=1n;for(let i=1;i<=r;i++)x=x*BigInt(n+1-i)/BigInt(i);return x;}
function newCap(n,r){const a=C(r+1,2), M=a*BigInt(r)*C(n,r)+BigInt(r)*C(n,r)-C(n,r-1);let top=0;for(let E=0;E<=n*n;E++){let q=Math.floor(E/n), b=E%n; if(a*(BigInt(n-b)*C(q,r)+BigInt(b)*C(q+1,r))<=M)top=E;else break;}return n*n-top;}
function sss(n,r){let mx=0;for(let E=0;E<=n*n;E++){let L=Math.max(0,E-n*r);if(BigInt(n)*BigInt(L)**BigInt(r+1)<=BigInt(r)*BigInt(n*(n-r))**BigInt(r+1))mx=E;else break;}return n*n-mx;}

for(const [n,r] of [[10,2],[64,8],[100,20],[100,99]])console.log({n,r,moment:newCap(n,r),sss:sss(n,r)});
for(let n=5;n<=100;n++)if(newCap(n,n-2)!==3||sss(n,n-2)>2)throw Error('near-full-rank check failed');
