const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const cols=(1<<30)-1,rows=(1<<25)-1,R=M.map(x=>cols^x),s=new Set([cols]);
for(const r of R)for(const c of [...s])s.add(c&r);
const bit=(x,i)=>(x>>i)&1, has=(b,i,j)=>bit(b.r,i)&&bit(b.c,j);
const pc=x=>{let z=0;while(x){x&=x-1;z++;}return z};
const all=[...s].filter(c=>c!==0).map(c=>({c,r:R.reduce((m,x,i)=>m|(((x&c)===c)?1<<i:0),0),w:pc(c)})).filter(b=>b.r);
const marks=[[2,18],[11,7],[12,12],[14,24],[17,27],[20,9]];
const D=[all.find(b=>b.r===((1<<0)|(1<<1)|(1<<5)|(1<<6)|(1<<13)|(1<<23))),all.find(b=>b.r===108)];
function slot(b,k){if(k<6&&!has(b,...marks[k]))return false;if(k<6&&has(b,20,15)||k<7&&has(b,2,9))return false;
switch(k){case 0:return !bit(b.r,11)&&!bit(b.r,4)&&!bit(b.r,5)&&bit(b.r,23);case 1:return !has(b,11,0);case 3:return has(b,11,0);case 5:return has(b,8,2);case 6:return has(b,10,7)&&has(b,20,15)&&!has(b,20,11)&&!has(b,8,12);case 7:return has(b,2,9);case 8:return bit(b.r,11);case 9:return !bit(b.c,12)&&!bit(b.r,11);default:return true;}}
const menus=Array.from({length:10},(_,k)=>all.filter(b=>slot(b,k)));

const js=Array.from({length:30},(_,i)=>i).filter(i=>bit(R[11],i)),K=1<<js.length,full=K-1;
function pack(c){let x=0;for(let i=0;i<js.length;i++)if(bit(c,js[i]))x|=1<<i;return x;}
function unpack(c){return js.reduce((v,j,i)=>v|(bit(c,i)<<j),0)}
const P=menus[1].map(b=>pack(b.c)),Q=menus[3].map(b=>pack(b.c)),S=menus[8].map(b=>pack(b.c));
let f=new Uint32Array(K),g=new Uint32Array(K);
for(const c of S)f[c]++;
for(let d=1;d<K;d*=2)for(let b=0;b<K;b+=2*d)for(let i=0;i<d;i++)f[b+i]+=f[b+d+i];
for(const a of P)for(const b of Q)g[full^(a|b)]++;
const hist=Array.from({length:js.length+1},()=>[0,0,0,0]);
let group=0,total=0,totalp=0,max=0;
for(let u=0;u<K;u++)if(g[u]){
 const k=pc(u),z=g[u]*f[u];hist[k][0]++;hist[k][1]+=g[u];hist[k][2]+=z;hist[k][3]+= +(f[u]===0);
 group++;total+=z;totalp+=g[u];max=Math.max(max,f[u]);
}
for(const u0 of [0,2360336,2360320,263184,2359312,2098192]){let u=pack(u0);console.log(JSON.stringify({mask:u0,residual:unpack(u),pairs:g[u],candidates:f[u],triples:g[u]*f[u]}));}
console.log(JSON.stringify({columns:js,group,totalp,total,empty:[g[0],f[0]],hist,max}));

const incident=M.flatMap((m,i)=>bit(m,12)?[i]:[]),rem=[0,2,4,5,6,7,9],out={};
for(const i of incident){
 let p=D.filter(b=>bit(b.r,i)).length,w=D.reduce((v,b)=>v+(bit(b.r,i)?b.w:0),0),u=D.reduce((v,b)=>v|(bit(b.r,i)?b.c:0),0);
 for(const k of rem){const G=menus[k].filter(b=>bit(b.r,i));if(G.length)p++;w+=G.reduce((v,b)=>Math.max(v,b.w),0);for(const b of G)u|=b.c;}
 out[i]={p,w,missing:R[i]&~u};
 if(i!==11&&(p<3||w<pc(R[i])||(R[i]&~u)))throw Error("upper test is not vacuous");
}
for(let j=0,u=19;j<32;j++,u=(31*u+11)&full){
 const got=S.reduce((n,x)=>n+ +( (x&u)===u),0);if(got!==f[u])throw Error("superset check");}
console.log(JSON.stringify({incidentUpper:out,directSupersetChecks:32}));
if(process.argv.includes("--jsonl"))for(let u=0;u<K;u++)if(g[u])console.log(JSON.stringify({residual:unpack(u),orderedPairs:g[u],slot8PerPair:f[u],triples:g[u]*f[u],afterIndependentUpperChecks:g[u]*f[u]}));
