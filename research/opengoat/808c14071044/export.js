const {gen,demand}=require("./panel.js"), fs=require("fs");
const b=gen(),out=Buffer.alloc(8*b.length);
const p=(n)=>{let c=0;for(;n;n&=n-1)c++;return c;};
const d=[];
for(let i=0;i<b.length;i++){out.writeUInt32LE(b[i][0],8*i);out.writeUInt32LE(b[i][1],8*i+4);const [r,c]=b[i];if(p(r)===4&&(r>>2&1)&&(c>>18&1)) d.push([i,demand(r,c)]);}
fs.writeFileSync("boxes.bin",out);fs.writeFileSync("demand.json",JSON.stringify(d));
