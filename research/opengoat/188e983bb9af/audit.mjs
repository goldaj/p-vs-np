const sat=(f,a)=>f.every(c=>c.some(l=>Boolean(a[Math.abs(l)])===(l>0)));
const cached=[[1,2],[-1,2]];
const maps=[{1:[3,true],2:[4,false]},{1:[5,false],2:[6,true]}];
// The source variable mapped to child variable i equals child[i] XOR flip.
const pull=(a,map)=>Object.fromEntries(Object.entries(map).map(([i,[src,flip]])=>[src,Boolean(a[i])!==flip]));
const rename=(f,map)=>f.map(c=>c.map(l=>{const [w,flip]=map[Math.abs(l)];return ((l>0)!==flip)?w:-w;}));
const srcCNF=maps.flatMap(m=>rename(cached,m));
let checked=0;
for(let mask=0;mask<4;mask++){
 const a={1:Boolean(mask&1),2:Boolean(mask&2),99:true}; if(!sat(cached,a))continue;
 const left=pull(a,maps[0]),right=pull(a,maps[1]);const joined={...left,...right};
 if(!sat(srcCNF,joined)||99 in joined||joined[4]!==true||joined[6]!==false)throw Error('bad inverse or support');
 checked++;
}
console.log({cacheModels:checked,rootClauses:srcCNF.length,rootVariables:[3,4,5,6]});
