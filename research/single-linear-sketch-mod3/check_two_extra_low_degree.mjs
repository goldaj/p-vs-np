let low=[];
for(let h=2;h<=6;h++){
 let first=0;
 for(let n=h;n<=h+3&&!first;n++){
  const B=[];
  for(let s=1;s<(1<<n);s++)if(s.toString(2).replaceAll("0","").length===h)B.push(s);
  for(let m=2;m<=4&&!first;m++){
   function rec(j,k,I){
    if(first)return;
    if(!k){if(!I) first=n;return}
    for(let i=j;i<=B.length-k;i++)rec(i+1,k-1,I&B[i]);
   }
   rec(0,m,(1<<n)-1);
  }
 }
 if(first!==Math.ceil(4*h/3))throw Error(h);
 low.push(first);
}
for(let h=2;h<=32;h++){
 const r=h>>2, s=h%4, x=r+ +(s>=2), y=r+ +(s===3);
 const u=Math.min(h-x-y,h),v=Math.min(h-x-y,h-u),b=h-Math.max(x,y);
 const sets=Array.from({length:5},()=>[]);
 let j=0;
 for(const [ids,w] of [[[0,1,2],x],[[0,1,3],y],[[0,4],u],[[1,4],v],[[2,3],b]]){
  for(let k=0;k<w;k++){for(const i of ids)sets[i].push(j);j++;}
 }
 for(const a of sets)while(a.length<h)a.push(j++);
 if(j!==Math.ceil(9*h/4))throw Error([h,j]);
 if(new Set(sets.map(a=>a.join(","))).size!==5)throw Error("duplicate");
 const membership=sets.reduce((w,a,i)=>{for(const t of a)w[t]|=1<<i;return w},Array(j).fill(0));
 if(membership.some(a=>membership.some(b=>(a|b)===31)))throw Error("small transversal");
}
console.log(low, "31 five-block checks");
