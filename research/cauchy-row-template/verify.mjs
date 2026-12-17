function pack(n,r,s){let out=[];if(s===1){for(let i=0;i<n;i++){let t=i%r;for(let j=0;j<(i<r?n:1);j++)out.push([i,t,j]);}return out;}
let ptr=0,q=n-s;
for(let i=0;i<n;i++){let budget=q,ts=new Set(),cols=new Set();while(budget&&ptr<r*(n-1)){let t=Math.floor(ptr/(n-1)), a=ptr%(n-1),len=Math.min(budget,n-1-a);ts.add(t);for(let j=a;j<=a+len;j++){if(cols.has(j))throw Error("collision");cols.add(j);out.push([i,t,j]);}ptr+=len;budget-=len;}
for(let t=0;t<r&&ts.size<s;t++)if(!ts.has(t)){let j=0;while(cols.has(j))j++;cols.add(j);ts.add(t);out.push([i,t,j]);}
}
return out;}
function check(n,r,s){
let E=pack(n,r,s), cells=new Set(),used=Array.from({length:n},()=>new Set()), p=Array.from({length:r},()=>Array.from({length:2*n},(_,i)=>i));
function root(t,x){return p[t][x]===x?x:(p[t][x]=root(t,p[t][x]));}
for(let [i,t,j] of E){if(i>=n||j>=n||t>=r||cells.has(i*n+j))throw Error("invalid cell");cells.add(i*n+j);used[i].add(t);let x=root(t,i),y=root(t,n+j);if(x===y)throw Error("cycle");p[t][x]=y;}
if(used.some(z=>z.size>s)||E.length!==Math.min(n*n,n*s+r*(n-1)))throw Error("cost");}
let cases=0;for(let n=1;n<=24;n++)for(let r=1;r<=n;r++)for(let s=1;s<=r;s++){check(n,r,s);cases++;}

console.log({cases});
