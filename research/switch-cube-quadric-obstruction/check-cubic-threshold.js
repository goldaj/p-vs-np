function partitions(n, f, lo=1, parts=[]) {
  if (!n) { f(parts); return; }
  for (let j=lo;j<=n;j++) partitions(n-j,f,j,[...parts,j]);
}
const pair=j=>j*(j+1)/2;
const triple=j=>(j+1)*j*(j-1)/6;
const moments=a=>[a.reduce((s,j)=>s+pair(j),0),a.reduce((s,j)=>s+triple(j),0)].join(',');
const rows=[];
for(let r=1;r<=8;r++) {
  const full=new Map();
  partitions(r,p=>full.set(moments(p),p));
  const Amax=pair(r);
  let negative=0,minBins=Infinity;
  for(let h=1;h<=Amax-r;h++) {
    function visit(left,lo,A,C,parts) {
      if(A>Amax) return;
      if(!left) {
        const p=full.get([A,C].join(','));
        if(p){negative++;minBins=Math.min(minBins,Math.max(h+parts.length,p.length));}
        return;
      }
      for(let j=lo;j<=left;j++)visit(left-j,j,A+pair(j),C+triple(j),[...parts,j]);
    }
    visit(r+h,1,0,0,[]);
  }
  if(negative!==(r===8?2:0)||(r===8&&minBins!==8))throw Error('partition discrepancy');
  rows.push({spare:r,negativePartitions:negative,minBins:Number.isFinite(minBins)?minBins:null});
}
console.log(JSON.stringify(rows));
