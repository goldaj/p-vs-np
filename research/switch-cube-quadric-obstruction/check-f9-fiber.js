// Run with Node.js. F9=F3[i]/(i^2-2) encoded by x+3y, primitive g=1+i.
const add=(x,y)=>(x%3+y%3)%3+3*((x/3|0)+(y/3|0))%9;
const mul=(x,y)=>((x%3)*(y%3)+2*(x/3|0)*(y/3|0))%3+3*(((x%3)*(y/3|0)+(y%3)*(x/3|0))%3);
const dir=[[1,4],[4,6],[6,7],[2,8],[7,2],[5,1],[3,5],[8,3]];
const scales=[1,4,6,7], rows=[], histogram={};
for(let y=1;y<9;y++)for(let z=1;z<9;z++){
 const labels=dir.flatMap(([u,v],j)=>{const Y=mul(y,u),Z=mul(z,v),d=add(add(1,Y),Z);
 const q=add(mul(d,d),mul(2,mul(Y,Z)));let p=scales.findIndex(s=>mul(mul(s,s),q)===4);
 return p<0?[]:[[j,p]];});
 const n=labels.length; histogram[n]=(histogram[n]||0)+1;
 rows.push({ratio:[y,z],labels});
}
if(histogram[4]!==32||histogram[5]!==32)throw Error('wrong relaxation');
let best=0,barg=null, checksumFeasible=[];
for(let z=0;z<4**7;z++){
 const phase=[0,...Array.from({length:7},(_,i)=>(z>>2*i)&3)];
 let sum=0,passed=true,first=null;
 for(const {ratio,labels} of rows){
   const ps=labels.map(([j,p])=>(p-phase[j]+4)%4), size=new Set(ps).size;
   sum+=size;
   if(ps.length===4&&(ps.reduce((a,b)=>a+b,0)-2)%4!==0)passed=false;
   if(size<4&&!first)first={ratio,phases:ps};
 }
 if(passed)checksumFeasible.push({phase,first});
 if(sum>best){best=sum;barg=phase;}
}
if(best!==208||checksumFeasible.length!==4||checksumFeasible.some(q=>!q.first))throw Error('wrong lift count');
console.log(JSON.stringify({histogram,choices:4**7,best,barg,checksumFeasible},null,2));
