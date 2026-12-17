const all=65535,g=0x1669;
let S=new Set();
for(let i=0;i<4;i++){let x=0;for(let j=0;j<16;j++)if(j>>i&1)x|=1<<j;S.add(x);S.add(x^all);}
const counts=[];
for(let d=1;d<=3;d++){const T=[...S];for(let i=0;i<T.length;i++)for(let j=i;j<T.length;j++){S.add(T[i]&T[j]);S.add(T[i]|T[j]);}counts.push(S.size);}
for(const y of [g,g^all]){
  const T=[...S].filter(a=>(a&~y)===0);
  for(const a of T)for(const b of T)if((a|b)===y)throw Error("unexpected depth four");
}
function h(x){return ((g>>(x&15))&1)^((g>>(x>>4))&1);}
let yes=0,E=0;
for(let a=0;a<256;a++) if(h(a)){yes++;for(let j=0;j<8;j++)if(!h(a^(1<<j)))E++;}
if(yes!==126||E!==896||counts.join(',')!=='58,742,17806')throw Error('wrong counts');
console.log({counts,yes,no:256-yes,E});
