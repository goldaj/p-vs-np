const p=257,m=3,R=1<<m,goal=R-1;
const T = Array.from({length:3**m},(_,i)=>Array.from({length:m},()=>{const z=i%3-1;i=(i/3)|0;return z}));
const cols=T.map(t=>Array.from({length:R},(_,j)=>t.reduce((a,x,i)=>a*((j>>i)&1?x:1),1)));
const mod=x=>((x%p)+p)%p;
const inv=Array.from({length:p},(_,i)=>{if(!i)return 0;for(let j=1;j<p;j++)if(i*j%p===1)return j;});
function fit(ids){const k=ids.length,A=Array.from({length:R},(_,r)=>[...ids.map(j=>mod(cols[j][r])),+(r===goal)]);let i=0;
for(let j=0;j<k;j++){const h=A.findIndex((v,l)=>l>=i&&v[j]);if(h<0)return null;[A[i],A[h]]=[A[h],A[i]];
const a=A[i],w=inv[a[j]];for(let l=j;l<=k;l++)a[l]=mod(a[l]*w);
for(let s=0;s<R;s++)if(s!==i){const b=A[s],q=b[j];if(q)for(let l=j;l<=k;l++)b[l]=mod(b[l]-q*a[l]);}i++;}
if(A.slice(k).some(row=>row[k]))return null;return A.slice(0,k).map(row=>row[k]);}
const counts=[],pairs=new Map();
for(let k=1;k<=5;k++){let n=0,tested=0;
function rec(S,i){if(S.length===k){tested++;let x=fit(S);if(!x)return;n++;
if(k===5)for(let a=0;a<5;a++)for(let b=a+1;b<5;b++){const key=S[a]+","+S[b], group=pairs.get(key)||[];group.push({S:[...S],abc:[x[a],x[b]],coef:x});pairs.set(key,group);}return;}for(;i<=T.length-(k-S.length);i++)rec([...S,i],i+1);}
rec([],0);counts.push({k,n,tested});}
let match={};for(const [pair,A] of pairs)for(const u of A)for(const v of A)for(const f of [-1,2])if(u.abc.every((x,j)=>mod(x*f)===v.abc[j])&&!match[f])match[f]={pair,u,v};
const data={T,counts,pairCount:pairs.size,match};
console.log(JSON.stringify({counts,pairCount:pairs.size,match},null,2));
if(counts.map(x=>x.n).join(",")!=="0,0,0,0,2"||pairs.size!==20||Object.keys(match).length) process.exitCode=1;
