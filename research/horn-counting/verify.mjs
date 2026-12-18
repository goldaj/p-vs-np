// Node: exact integer checks for the bounded fixtures.
{
let seed=9844;const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
let cases=0,pchecks=0;
for(let n=0;n<=9;n++)for(let iter=0;iter<100;iter++){
 let H=Array.from({length:n},(_,i)=>(rand()%4===0)?-1:((rand()&((1<<i)-1))&(rand()&((1<<i)-1))));
 let exact=0;
 for(let a=0;a<1<<n;a++)if(H.every((body,i)=>body<0||(a&body)!==body||(a>>i&1)))exact++;
 let sums=Array(n+1).fill(0);
 for(let U=0;U<1<<n;U++){
  let req=0, sign=1,good=true;
  for(let i=n-1;i>=0;i--){
   let has=!!(req>>i&1),free=!!(U>>i&1);
   if(has&&free){good=false;break}
   if(!has&&!free){if(H[i]<0){good=false;break}req|=H[i];sign=-sign}
  }
  if(good)sums[U.toString(2).replaceAll('0','').length]+=sign;
 }
 for(let k=1;k<=n+2;k++){
  const m=1<<k;const got=sums.slice(0,k).reduce((a,c,u)=>a+c*(1<<u),0);if((got-exact)%m!==0)throw Error(JSON.stringify({n,H,k,got,exact}));pchecks++;
 }
 cases++;
}
console.log({cases,pchecks});
}
{
let z=5517;const r=()=>{z^=z<<13;z^=z>>>17;z^=z<<5;return z>>>0};let N=0,cyc=0;
for(let n=0;n<10;n++)for(let q=0;q<125;q++){
 let clauses=Array.from({length:n},()=>[[],[]]);
 for(let v=0;v<n;v++)if(r()%4){let i=r()%n;if(i!==v)clauses[i][r()%2].push(v)}
 for(let i=0;i<n;i++)clauses[i]=clauses[i].filter(b=>b.length||r()%12===0);
 let nxt=Array(n).fill(-1);
 for(let i=0;i<n;i++)for(let b of clauses[i])for(let v of b){if(nxt[v]>=0)throw Error('multiple use');nxt[v]=i;}
 let exact=0;
 for(let a=0;a<1<<n;a++)if(clauses.every((L,i)=>(a>>i&1)||L.every(B=>!B.every(v=>a>>v&1))))exact++;
 const inCycle=Array(n).fill(false), cycles=[];let seen=new Set();
 for(let i=0;i<n;i++){let p=i, seq=[],mp=new Map();while(p>=0&&!seen.has(p)&&!mp.has(p)){mp.set(p,seq.length);seq.push(p);p=nxt[p]}if(mp.has(p)){let c=seq.slice(mp.get(p));for(let v of c)inCycle[v]=true;cycles.push(c)}for(let v of seq)seen.add(v)}
 const memo=new Map();function local(v,own,prev=null,bit=0){let a=1;for(let B of clauses[v]){let t=1,f=1;for(let w of B){if(w===prev){f*=bit;continue}let m=tree(w);t*=m[0]+m[1];f*=m[1];}a*=own?t:t-f;}return a}
 function tree(v){if(!memo.has(v))memo.set(v,[local(v,0),local(v,1)]);return memo.get(v)}
 let got=1;for(let i=0;i<n;i++)if(nxt[i]<0){let a=tree(i);got*=a[0]+a[1]}
 for(let C of cycles){cyc++;let a=0;for(let b=0;b<1<<C.length;b++){let w=1; for(let j=0;j<C.length;j++){let p=(j+C.length-1)%C.length;w*=local(C[j],b>>j&1,C[p],b>>p&1)}a+=w}got*=a}
 if(got!==exact)throw Error(JSON.stringify({clauses,got,exact}));N++;
}
console.log({N,cyc});
}
