function tab(n,d,e,K){let r=Math.floor(e/d)+1,q=n*r-d+2*(e%d)-1;
 const C=new Map(),edit=(w,i,m)=>{let v=w.slice();v[i]+=m;return v.sort((a,b)=>a-b)};
 const obs=(w,l)=>l+w.slice(1,d+1).reduce((a,b)=>a+b,0)>e;
 function S(w,l,k){if(obs(w,l))return true;if(!k)return false;const key=[k,l,...w].join(',');if(C.has(key))return C.get(key);
 let y=false;for(let i=0;i<n&&!y;i++)if(i===0||w[i]!==w[i-1])y=S(edit(w,i,1),l,k-1)&&S(edit(w,i,-1),l+1,k-1);C.set(key,y);return y;}
 let R=new Map();function T(w,nleft,left,b){if(nleft===0){if(left===0&&obs(w,0))R.set(w.join(','),w);return}
 if(w.length===d && w.slice(1).reduce((a,b)=>a+b,0)+Math.floor(left/nleft)<=e)return;
 for(let a=b;a<=left/nleft;a++)T([...w,a],nleft-1,left-a,a);}
 T([],n,q,0);let counts=[R.size];
 for(let k=1;k<=Math.min(K,q)&&R.size;k++){let N=new Map();for(let x of R.values())for(let i=0;i<n;i++)if(x[i]>0&&(i===0||x[i]!==x[i-1])){let y=edit(x,i,-1),key=y.join(',');if(!N.has(key)&&S(y,0,k))N.set(key,y)}R=N;counts.push(R.size);}return counts;}
let tested=0,out=[];
for(let d=3;d<=4;d++)for(let e=0;e<=9;e++){let r=Math.floor(e/d)+1,s=e%d;let K=2*(r+s);let n0=Math.max(2*d,d+r+s,2*d+1+Math.max(0,r+s-2)+2*K);let checks=[];for(let n=2*d;n<=n0;n++){checks.push(tab(n,d,e,K));tested++}if(!checks.every(x=>x[x.length-1]===0))throw Error('nonempty terminal '+[d,e]);out.push({d,e,n0,K,tail:checks.at(-1)});} console.log(JSON.stringify({tested,out},null,2));