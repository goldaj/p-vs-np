"use strict";
const M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022848,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688];
const ALL=(1<<30)-1,r=7,c=2, base=2**30;
function gen(m){
 const z=m.map(v=>ALL^v),cs=new Set([ALL]);for(const x of z)for(const y of [...cs])if(x&y)cs.add(x&y);
 const out=new Map();
 for(const x of cs){let rows=0;for(let i=0;i<z.length;i++)if((z[i]&x)===x)rows|=1<<i;if(rows)out.set(rows*base+x,[rows,x]);}
 return out;
}
const regular=gen(M.map((v,i)=>i===r?v|1<<c:v)),formal=gen(M);
let byRow=0,byColumn=0,newWithCell=0;
for(const [k,[rr,cc]] of formal)if(!regular.has(k)){if(!(rr>>r&1)||!(cc>>c&1))throw Error("new misses cell");newWithCell++;}
for(const [k,[rr,cc]] of regular)if(!formal.has(k)){
 if(!(rr>>r&1)&&(cc>>c&1)&&formal.has((rr|1<<r)*base+cc))byRow++;
 else if((rr>>r&1)&&!(cc>>c&1)&&formal.has(rr*base+(cc|1<<c)))byColumn++;
 else throw Error("not a single endpoint extension");
}
const q={formal:formal.size,regular:regular.size,newWithCell,byRow,byColumn};
if(JSON.stringify(q)!=='{"formal":362765,"regular":360905,"newWithCell":41501,"byRow":16505,"byColumn":23136}')throw Error("counts");
console.log(JSON.stringify(q));
