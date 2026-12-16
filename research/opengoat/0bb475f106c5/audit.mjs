function scores(m,x){
 const q=2**m,logu=q*Math.log1p(-x/q),u=Math.exp(logu);
 const logR=Math.log(-Math.expm1(logu)),logT=logu-Math.LN2;
 const logxratio=2*(Math.log(Math.log(m))-Math.log(x));
 const full=Math.exp(logxratio+m*logR);
 let logterm=m*logR, sum=Math.exp(logterm);
 for(let j=1;j<=Math.floor(m/2);j++){logterm+=Math.log(m-j+1)-Math.log(j)+logT-logR;sum+=Math.exp(logterm);}
 return [full,Math.exp(logxratio)*sum];
}
for(const m of [16,32,64,128,256,512]) {
 let bestA=[0,0],bestB=[0,0];
 for(let i=100;i<=Math.ceil(800*Math.log(m));i++){const x=i/100;const [a,b]=scores(m,x);if(a>bestA[0])bestA=[a,x];if(b>bestB[0])bestB=[b,x];}
 console.log({m,full:bestA,truncated:bestB,ratio:bestB[0]/bestA[0]});
}
