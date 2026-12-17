let count=0;
for(let n=1;n<=7;n++)for(let h=2;h<=n;h++){
 const pop=x=>x.toString(2).replaceAll("0","").length;
 const bs=[];
 for(let s=1;s<(1<<n);s++)if(pop(s)===h)bs.push(s);
 for(let m=3;m<=5;m++){
  let found=false;
  function scan(f,start){
   if(f.length===m){
    let proper=true,matching=false;const e=[];
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(f[i]&f[j]){
     e.push((1<<i)|(1<<j));
     for(let k=j+1;k<m;k++)if(f[i]&f[j]&f[k])proper=false;
    }
    for(const a of e)for(const b of e)if(!(a&b))matching=true;
    let tau=n+1;
    for(let s=1;s<(1<<n);s++)if(f.every(b=>s&b))tau=Math.min(tau,pop(s));
    if((tau>=m-1)!==(proper&&!matching))throw Error("transversal");
    count++;found ||= (tau>=m-1);return;
   }
   for(let j=start;j<=bs.length-(m-f.length);j++)scan([...f,bs[j]],j+1);
  }
  if(m<=bs.length&&(n<=6||m<=3))scan([],0);else continue;
  if(found!==(n>=(m-3)*h+Math.ceil(3*h/2)))throw Error([n,h,m,found]);
 }
}
if(count!==48188)throw Error(count);
console.log(count);
