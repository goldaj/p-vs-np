function rank(rows){
  const a=rows.slice(); let k=0;
  for(let bit=1;bit<65536;bit<<=1){
    const j=a.findIndex((v,i)=>i>=k&&(v&bit));if(j<0)continue;
    [a[j],a[k]]=[a[k],a[j]];
    for(let i=k+1;i<a.length;i++)if(a[i]&bit)a[i]^=a[k];
    k++;
  }
  return k;
}
function compact(x,mask,n){let r=0,k=0;for(let i=0;i<n;i++)if(mask>>i&1){r|=(x>>i&1)<<k;k++;}return r}
function ranks(x,n){
  const size=1<<n, out=[];
  for(let j=0;j<size;j++){
    const rows=Array(1<<pop(j)).fill(0);
    for(let y=0;y<size;y++) if(x>>y&1)rows[compact(y,j,n)]|=1<<compact(y,(size-1)^j,n);
    out.push(rank(rows));
  }
  return out;
}
function pop(x){let c=0;for(;x;x&=x-1)c++;return c}
function validate(x,n){
  const a=ranks(x,n);
  for(let j=0;j<a.length;j++)for(let k=0;k<a.length;k++){
    if(a[k]>a[j]*2**pop(j^k))throw new Error(JSON.stringify({n,x,j,k,a}));
  }
}
let count=0;
for(let x=0;x<256;x++){validate(x,3);count++;}
let state=91274377;
for(let i=0;i<2048;i++){state=(Math.imul(state,1664525)+1013904223)>>>0;validate(state>>>16,4);count++;}
for(let k=0;k<16;k++){
  let t=0;for(let z=0;z<16;z++)if((z&3)===(z>>2))t|=1<<z;
  const expected=2**pop((k^(k>>2))&3);
  if(ranks(t,4)[k]!==expected)throw new Error("doubled-word mismatch");
}
console.log(JSON.stringify({tensors:count,checkedCutPairs:256*64+2048*256,doubledWordCuts:16}));
