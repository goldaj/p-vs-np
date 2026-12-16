const round=(n,q)=>{
 let st=new Map([[Array(n).fill(0).join(","),Array(n).fill(0)]]);
 for(let t=0;t<q;t++){const next=new Map();for(const a of st.values())for(const s of [-1,1]){const b=a.slice();b[0]+=s;b.sort((x,y)=>x-y);next.set(b.join(","),b);}st=next;}
 return [...st.values()];
};
let checks=0;
for(let n=4;n<=8;n++)for(let e=0;e<=8;e++){
 const q=(Math.floor(e/2)+1)*n-(e%2?0:2);
 for(const a of round(n,q)){
  const l=(q-a.reduce((s,v)=>s+v,0))/2;
  if(l+a[1]+a[2]<=e)throw new Error(JSON.stringify({n,e,q,a}));
  checks++;
 }
}
console.log("Passed "+checks+" reachable endpoint score states.");
