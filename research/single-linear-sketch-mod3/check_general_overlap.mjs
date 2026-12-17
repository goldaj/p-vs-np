let checked=0;
const pc=x=>{let b=0;for(;x;x&=x-1)b++;return b};
for(let n=1;n<=6;n++)for(let h=2;h<=n;h++){
 const B=[];for(let s=1;s<(1<<n);s++)if(pc(s)===h)B.push(s);
 function scan(f,j,U){
  if(f.length>=2){
   let tau=n+1;
   for(let s=1;s<(1<<n);s++)if(pc(s)<tau&&f.every(b=>b&s))tau=pc(s);
   if(f.length*h-pc(U)>(f.length-tau)*Math.floor(3*h/2))throw Error([f,tau]);
   checked++;
  }
  if(f.length===6)return;
  for(let k=j;k<B.length;k++)scan([...f,B[k]],k+1,U|B[k]);
 }
 scan([],0,0);
}
if(checked!==82134)throw Error(checked);
console.log(checked);
