const palette=[0,2,1,3,0,4,1,2,0,3,1,4],m=12,n=17;
const rows=palette.map((a,i)=>{const r=Array(n).fill(0n);r[a]=1n;r[5+i]=1n;r[5+(i+1)%m]=1n;return r});
for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(palette[i]===palette[j]&&Math.min(j-i,m-(j-i))<3)throw Error('not induced');
function det(src){let x=src.map(r=>r.slice()),N=x.length,p=1n,sgn=1n;for(let i=0;i<N-1;i++){let k=i;while(k<N&&x[k][i]===0n)k++;if(k===N)return 0n;if(k!==i){[x[k],x[i]]=[x[i],x[k]];sgn=-sgn;}let a=x[i][i];for(let j=i+1;j<N;j++)for(let l=i+1;l<N;l++){let v=x[j][l]*a-x[j][i]*x[i][l];if(v%p!==0n)throw Error('division');x[j][l]=v/p;}p=a;for(let j=i+1;j<N;j++)x[j][i]=0n;}return sgn*x[N-1][N-1];}
let sample,hist={},cols=[];function go(i){if(cols.length===m){let z=det(rows.map(r=>cols.map(j=>r[j])));let a=String(z<0n?-z:z);hist[a]=(hist[a]??0)+1;if(a==='1'&&!sample)sample=cols.slice();return;}for(let j=i;j<=n-(m-cols.length);j++){cols.push(j);go(j+1);cols.pop();}}go(0);
let cycle=Array(5).fill(0);palette.forEach((v,i)=>cycle[v]+=i%2===0?1:-1);
console.log(JSON.stringify({cycle,checked:Object.values(hist).reduce((a,b)=>a+b,0),hist,sample,det:String(det(rows.map(r=>sample.map(j=>r[j]))))}));