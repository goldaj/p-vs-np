"use strict";
const L=[1,2,4,8,16,32,64],v=[];
for(const a of L)for(const b of L)for(const c of L)for(const d of L)
 if(a<=b&&b<=c&&c<=d&&a+b+c+d>=128&&!(a>=8&&b>=16&&c>=32&&d>=64))v.push([a,b,c,d]);
const hist={equal32:0,two32_64:0,tri64:0,pair64_big32:0,pair64_small:0};
for(const [a,b,c,d] of v){
 if(d===32&&a===32)hist.equal32++;
 else if(a<=4&&b===32&&c===32&&d===64)hist.two32_64++;
 else if(a<=4&&b===64&&c===64&&d===64)hist.tri64++;
 else if(a<=4&&b===32&&c===64&&d===64)hist.pair64_big32++;
 else if(a+b<32&&c===64&&d===64)hist.pair64_small++;
 else throw Error("missing "+[a,b,c,d]);
}
if(JSON.stringify(hist)!=='{"equal32":1,"two32_64":3,"tri64":3,"pair64_big32":3,"pair64_small":13}')throw Error("counts");
console.log(JSON.stringify(hist));
