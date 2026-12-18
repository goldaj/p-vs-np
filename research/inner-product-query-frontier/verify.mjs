// Node: exact integer-scaled Bellman checks.
function value(n,M,D){
 let V=Array.from({length:n+1},()=>Array(n+1).fill(0n)),
 scale=(1n<<BigInt(2*n+2))*BigInt(D),
 L=(1n<<BigInt(2*n+2))*BigInt(M);
 for(let d=0;d<=2*n;d++)for(let r=0;r<=n;r++){
  let a=d-2*r;if(a<0||a+r>n)continue;
  let m=!a?scale>>BigInt(r+1):0n;
  if(a){let x=-L+V[r][a-1];if(x>m)m=x}
  if(r){let x=-L+(V[r-1][a]+V[r-1][a+1])/2n;if(x>m)m=x;}
  V[r][a]=m;
 }
 return [V[n][0],scale,L];
}
let bad=null,F=0;
outer:for(let n=1;n<=30;n++)for(let d=1;d<=200;d++){
 let [v,s,l]=value(n,1,d);let shallow=s>>BigInt(n+1),deep=(s-3n*BigInt(n)*l)/2n, line=shallow>deep?shallow:deep;
 if(v!==line){bad=[n,d,String(v),String(line)];break outer}
 F++;
}
if(bad)throw Error(JSON.stringify(bad)); console.log({F,bad});