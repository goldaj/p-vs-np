// Node 20+: exhaustive primitive check of repeated-wire normalization.
let checked=0;
for(let a=1;a<=9;a++)for(let b=1;b<=9;b++)for(let length=0;length<=7;length++) {
 for(let mask=0;mask<(1<<length);mask++){
  let ones=0;
  for(let j=0;j<length;j++)ones+=(mask>>j)&1;
  for(const [d,copies] of [[a,b],[b,a]]) {
   let out=0;
   for(let j=0;j<length;j++)for(let r=0;r<copies;r++)out+=(mask>>j)&1;
   if((out%(a*b)===0)!==(ones%d===0))throw Error('MOD mismatch');
   checked++;
  }
 }
}
// The two-input identity alternative also works for source constants.
for(const x of [0,1])if((x===1?(x|0):(x&1))!==x)throw Error('identity mismatch');
console.log(JSON.stringify({checked,maxFanIn:63}));
