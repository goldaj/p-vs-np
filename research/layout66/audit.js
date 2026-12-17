const W=[[0,0,0],[0,1,0],[0,0,1]],D=[[1,0,0],[1,1,0],[0,0,1]],M=[[2,0,0],[2,1,0],[0,0,1]];
const x=[1,0,0],y=[1,-1,0],u=[1,1,0],v=[1,0,0];
const dot=(a,b)=>a.reduce((s,t,i)=>s+t*b[i],0), mv=(A,x)=>A.map(a=>dot(a,x));
const mm=(A,B)=>A.map(row=>B[0].map((_,j)=>dot(row,B.map(r=>r[j]))));
const score=(a,b)=>a[0]*b[0]+a[2]*b[2];
const plus=(A,B)=>A.map((row,i)=>row.map((v,j)=>v+B[i][j]));
const outer=(a,b)=>a.map(x=>b.map(y=>x*y));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
if (!eq(plus(plus(M,outer(u.map(z=>-4*z),v)),outer(u,v.map(z=>2*z))),W))throw Error("fit blue");
if (!eq(plus(M,outer(u.map(z=>-z),v)),D))throw Error("fit green left");
if (!eq(plus(M,outer(u,v.map(z=>-z))),D))throw Error("fit green right");
if (score(x,y)!==1||eq(mv(W,mv(D,x)),[0,0,0]))throw Error("initial or kernel");
let power=0,mixed=0;
for(const A of [W,mm(W,D),mm(D,W)]){let a=x,b=y;for(let n=1;n<=9;n++){
 a=mv(A,a);b=mv(A,b);if(score(a,b)!==0)throw Error("power");power++;
}}
for(let n=1;n<=9;n++)for(let d=-1;d<n;d++){
 let a=x,b=y;for(let i=0;i<n;i++){let A=i===d?D:W;a=mv(A,a);b=mv(A,b)}
 if(score(a,b)!==+(n===1&&d===0))throw Error("word");mixed++;
}
console.log({power,mixed});
