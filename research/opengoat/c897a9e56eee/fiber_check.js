"use strict";
for(let q=0;q<8;q++){
 let extreme=[];
 for(let l=0;l<8;l++){
  let w=0;
  for(let z=0;z<8;z++){
   const a=z&1,b=z>>1&1,c=z>>2&1;
   let u=a*b*c ^ ((q&1)*a*b) ^ ((q>>1&1)*a*c) ^ ((q>>2&1)*b*c);
   for(let i=0;i<3;i++)u^=((l>>i)&1)*((z>>i)&1);
   w+=u;
  }
  if(w===1||w===7)extreme.push({l,w});
 }
 if(extreme.length!==1)throw Error("extreme vector not unique");
 console.log(q,extreme[0]);
}
