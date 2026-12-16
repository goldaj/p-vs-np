const bad=(a,b)=>Math.abs(a-b)!==1?1:0;
const br=p=>p.reduce((x,a,i)=>x+bad(a,i+1<p.length?p[i+1]:p.length),0);
const perms=function*(n,x=[]){if(x.length===n){yield x;return}for(let a=0;a<n;a++)if(!x.includes(a))yield* perms(n,[...x,a]);};
let tests=0,drops=0;
for(let n=0;n<=7;n++)for(const p of perms(n)){
 if((br(p)===0)!==p.every((v,i)=>v===i))throw Error('zero is not identity');
 for(let k=1;k<=n;k++){const next=p.slice(0,k).reverse().concat(p.slice(k));const v=k<n?p[k]:n;
  if(br(next)-br(p)!==bad(p[0],v)-bad(p[k-1],v))throw Error('boundary mismatch');
  tests++;if(br(next)<br(p))drops++;}
}
console.log(JSON.stringify({tests,drops}));