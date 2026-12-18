// Run with Node.js. This is a finite audit, not a Lean hand-in.
function enumerate(){
 const parity=x=>{x^=x>>8;x^=x>>4;return 0x6996>>(x&15)&1;};
 const D=Uint8Array.from({length:512},(_,x)=>Number((x&7)===7)^Number((x&56)===56)^Number((x&448)===448));
 const W=Int16Array.from(D,x=>1-2*x);
 for(let d=1;d<512;d*=2)for(let a=0;a<512;a+=2*d)for(let j=0;j<d;j++){const h=W[a+j],k=W[a+j+d];W[a+j]=h+k;W[a+j+d]=h-k;}
 const m3={},m4={},high=[],exc=[];let d3=0,d4=0;
 function rref(n,r,callback){
  const piv=[];
  function choose(i){
   if(piv.length===r){const pMask=piv.reduce((z,p)=>z|(1<<p),0);
    const opts=piv.map(p=>{const f=((1<<n)-1)&~((1<<(p+1))-1)&~pMask;let a=[];for(let s=f;;s=(s-1)&f){a.push(s|(1<<p));if(!s)break;}return a;});
    const rows=[];
    function prod(k){if(k===r){callback(rows);return;}for(const x of opts[k]){rows.push(x);prod(k+1);rows.pop();}}
    prod(0);return;
   }
   for(let p=i;p<=n-(r-piv.length);p++){piv.push(p);choose(p+1);piv.pop();}
  }choose(0);
 }
 function affine(r,check){const n=1<<r, arr=new Int16Array(n),vec=new Int16Array(n);
  rref(9,r,rows=>{
   if(r===3)d3++;else d4++;
   vec[0]=0;arr[0]=W[0];
   for(let j=1;j<n;j++){const b=j&-j;vec[j]=vec[j^b]^rows[31-Math.clz32(b)];arr[j]=W[vec[j]];}
   for(let d=1;d<n;d*=2)for(let a=0;a<n;a+=2*d)for(let j=0;j<d;j++){const u=arr[a+j],v=arr[a+j+d];arr[a+j]=u+v;arr[a+j+d]=u-v;}
   for(let y=0;y<n;y++)check(rows,y,((512/n)-arr[y]/n)/2);
  });
 }
 affine(3,(rows,y,k)=>{m3[k]=(m3[k]??0)+1;if(k===50)exc.push([rows.slice(),y]);else if(k>36)high.push([rows.slice(),y,k]);});
 affine(4,(_rows,_y,k)=>{m4[k]=(m4[k]??0)+1;});
 if(high.some(a=>a[2]>40)||Object.keys(m4).some(k=>+k>28))throw Error("large intersection");
 function coordinates(rows,y){
  let base=null,lin=[];
  for(let x=0;x<512;x++){let q=0;rows.forEach((v,j)=>{q|=parity(x&v)<<j;});if(q===y)base??=x;else if(q===0)lin.push(x);if(y===0&&q===0)lin.push(x);}
  const span=[0],has=new Set([0]);for(const x of lin){if(has.has(x))continue;for(const z of span.slice()){span.push(z^x);has.add(z^x);}}
  if(base===null||span.length!==64)throw Error("coordinates");
  return span.map(x=>D[x^base]);
 }
 let U=0,least=64,minSlack=64;
 for(const [rows,y,k] of high){
  const vals=coordinates(rows,y); if(vals.reduce((a,b)=>a+b,0)!==k)throw Error("arr mismatch");
  const wt=Int16Array.from(vals);
  for(let d=1;d<64;d*=2)for(let a=0;a<64;a+=2*d)for(let j=0;j<d;j++){const h=wt[a+j],v=wt[a+j+d];wt[a+j]=h+v;wt[a+j+d]=h-v;}
  rref(6,2,p=>{const a=wt[p[0]],b=wt[p[1]],z=wt[p[0]^p[1]],counts=[(k+a+b+z)/4,(k-a+b-z)/4,(k+a-b-z)/4,(k-a-b+z)/4];
   for(const c of counts){U++;least=Math.min(least,c);minSlack=Math.min(minSlack,36-k+c);if(k-c>36)throw Error("relative deletion bound");}
  });
 }
 return {d3,d4,m3,m4,exceptional:exc,high:high.length,U,least,minSlack};
}

const r=enumerate();
const expected={"d3":788035,"d4":3309747,"m3":{"0":343,"8":41076,"12":256221,"14":658875,"16":1044435,"18":1500282,"20":1492785,"22":781452,"24":343686,"26":116718,"28":55909,"30":7203,"32":3969,"34":1029,"38":294,"50":3},"m4":{"0":43659,"4":2091957,"6":6755385,"8":16143393,"10":15616251,"12":9127230,"14":2484006,"16":601230,"18":76146,"20":14406,"22":1953,"24":147,"26":147,"28":42},"exceptional":[[[1,2,4],7],[[8,16,32],7],[[64,128,256],7]],"high":294,"U":765576,"least":2,"minSlack":0};
if(JSON.stringify(r)!==JSON.stringify(expected))throw Error(JSON.stringify(r));
console.log(JSON.stringify(r,null,2));
