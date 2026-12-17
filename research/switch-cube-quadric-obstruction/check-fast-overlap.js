// Run with Node.js. Uses the exact projective pencil-and-boundary count.
function sweep(p){const mod=x=>(x%p+p)%p,S=new Set(Array.from({length:p-1},(_,i)=>(i+1)**2%p)),chi=x=>mod(x)===0?0:S.has(mod(x))?1:-1;let a=1;while(chi(a)!==-1)a++;let cov=0,par=0;const points=[];for(let y=0;y<p;y++)for(let z=0;z<p;z++)points.push([1,y,z]);for(let z=0;z<p;z++)points.push([0,1,z]);points.push([0,0,1]);const A=[[1,1,1],[1,1,-1],[1,-1,1]];const nondeg=M=>{let b=M.map(x=>x.map(mod)),r=0,det=1;for(let k=0;k<b.length;k++){let i=b.findIndex((x,j)=>j>=k&&x[j]);if(i<0){let s;for(let x=k;x<b.length&&!s;x++)for(let y=x+1;y<b.length;y++)if(b[x][y]){s=[x,y];break;}if(!s)break;const [x,y]=s;for(let j=0;j<b.length;j++)b[x][j]=mod(b[x][j]+b[y][j]);for(let j=0;j<b.length;j++)b[j][x]=mod(b[j][x]+b[j][y]);i=x;}[b[i],b[k]]=[b[k],b[i]];for(let j=0;j<b.length;j++)[b[j][i],b[j][k]]=[b[j][k],b[j][i]];const c=b[k][k];det=mod(det*c);let inv=1;while(mod(c*inv)!==1)inv++;for(let x=k+1;x<b.length;x++)for(let y=k+1;y<b.length;y++)b[x][y]=mod(b[x][y]-b[x][k]*b[k][y]*inv);r++;}return [r,det];};

let inv=Array(p).fill(0);for(let i=1;i<p;i++){for(let j=1;j<p;j++)if(i*j%p===1){inv[i]=j;break;}}
const conic=Array.from({length:p+1},(_,t)=>t===p?[-1,0,1]:[-((1-t)**2),1,t*t]);
const q=(x,y,z)=>(x+y+z)**2-4*y*z;
let mn=1e20,mx=-1,arg=[],verified=0;
for(let u=1;u<p;u++)for(let v=1;v<p;v++){
 if(u===1&&v===1)continue;
 const D=[1,u,v];let surf=p*p+p+1,pz=0,qz=0,both=0;
 let roots=new Set([0,p,mod(-inv[u]),mod(-inv[v]),mod(-inv[u*v%p])]);
 for(const k of roots){let s=k===p?0:1,t=k===p?1:k,M=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>i<3&&j<3?A[i][j]*(s+t*D[i]*D[j]):i===j&&i===3?-a*s:i===j&&i===4?-a*t:0));const [r,d]=nondeg(M);if(r%2===0)surf+=p**(3-r/2)*chi((r%4===0?1:-1)*d);}
 for(const [x,y,z] of conic){let c=chi(q(x,u*y%p,v*z%p));pz+=1-c;both+=!c;qz+=1-chi(q(x,inv[u]*y%p,inv[v]*z%p));}
 const ov=(surf-pz-qz+both)/4;
 if(!Number.isInteger(ov)||ov<0)throw Error([p,u,v,surf,pz,qz,both]);
 if(p<=13){let direct=0;for(let y=1;y<p;y++)for(let z=1;z<p;z++)if(chi(q(1,y,z))===-1&&chi(q(1,u*y%p,v*z%p))===-1)direct++;if(ov!==direct)throw Error([p,u,v,ov,direct]);}
 if(ov<mn){mn=ov;arg=[u,v];}mx=Math.max(mx,ov);verified++;
}
return {p,verified,mn,mx,arg,predicted:Math.floor(p*(p-1)/4)};
}
for (const p of [3,5,7,11,13,101,103,127,151]) {
 const s=sweep(p);
 if(p>3&&s.mn!==s.predicted)throw Error(JSON.stringify(s));
 console.log(s);
}
