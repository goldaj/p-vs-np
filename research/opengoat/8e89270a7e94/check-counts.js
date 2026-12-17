const factorial=[1n],cycles=[1n];
for(let n=1;n<=20;n++)factorial[n]=factorial[n-1]*BigInt(n);
for(let n=1;n<=20;n++){
  cycles[n]=0n;
  for(let r=3;r<=n;r++)cycles[n]+=factorial[n-1]/factorial[n-r]/2n*cycles[n-r];
}
const counts=[];
for(let n=4;n<=10;n++){
  let result=0n;
  for(let j=4;j<=n;j++){
    const choose=factorial[n]/(factorial[j]*factorial[n-j]);
    result+=choose*(factorial[j]*BigInt(j-3)/2n)*cycles[n-j];
  }
  counts.push(String(result));
}
if(counts.join(',')!=='12,120,1080,10500,110040,1242864,15130080')throw Error('wrong counts');
console.log(counts.join(','));
