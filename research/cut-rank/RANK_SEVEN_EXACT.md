# Rank seven: sharp maximum of 33 incidences

A subcubic C4-free binary matrix of rank exactly seven has at most **33 ones**. The direct sum of a Fano block (rank four, 21 ones) and the [sharp rank-three witness](RANK_THREE_ANALYTIC.md) attains it. The upper bound combines a written exclusion for 34 and 35 with the included reproducible finite check for 36.

Write E for the incidence count. The [sharp general bound](SHARP_SUBCUBIC_CROSSING_BOUND.md) gives E≤36. Suppose E≥34. The matrix is connected: the split bounds from the rank-one through rank-six maxima are at most 33 for 1+6, 2+5, or 3+4, and every finer partition can be grouped into such a split. A leaf pivot removes at most three ones and drops rank by one, contradicting [the rank-six cap of 30](RANK_SIX_EXACT.md). Two overlapping weight-two supports span two distinct independent rows; deleting their three columns drops rank at least two and costs at most nine ones, contradicting [the rank-five cap of 24](RANK_FIVE_CLASSIFICATION.md). Apply the same reasoning to columns. Now all hypotheses of the [strong dimension inequality](CLEAN_EDGE_SLACK_AND_ODD_RANKS.md) hold. Each shore has at least 12 nonzero vertices by degree, and a shore of 13 would give 2694≤2553, impossible. Thus the matrix is 12 by 12.

**34 and 35.** Delete the two columns of a weight-two row. The remaining matrix N has 11 nonzero rows and 10 nonzero columns: every cubic row lost at most one entry by C4-freeness, and any other weight-two row had disjoint support. The rank drops to at most six, minimum degree is at least two, and N has at least 28 ones. It is connected, since every proper rank split through total rank six has at most 27 ones. If two weight-two row supports of N intersect, deleting their three columns leaves at least 19 ones at rank at most four. By the [exact non-Fano rank-four cap](RANK_FOUR_NON_FANO.md), that remainder must be a Fano block. Four of the 11 rows of N would then have their entire supports contained in the three deleted columns, each support at least two. There are only three unordered pairs among these columns and none may repeat: impossible. Thus N itself satisfies the dimension inequality on its row shore, giving 2278≤2184, impossible.

**36.** The 12-by-12 matrix is cubic on both shores. Any row meets exactly six others, so pick two disjoint rows and normalize them to 012 and 345. Their two sets of six neighboring rows among the remaining ten must intersect. Normalize a common neighbor to 036; it takes exactly one element of each of the two disjoint rows and a third element outside them. The program below chooses further triples, filling the least unsaturated column at each stage. Any completion inserts every as-yet-unselected row through that column before advancing; those rows can be inserted in increasing list order, so no completion is lost. No pair may repeat and no column may exceed degree three. Rank can only increase as rows are added. Across **367,173 recursive states**, no completion of rank at most seven exists. Run the code with Node.js as plain JavaScript.

```js
const N=12, MAX_RANK=7;
const T=Array.from({length:N},()=>[]);
for(let a=0;a<N;a++) for(let b=a+1;b<N;b++) for(let c=b+1;c<N;c++){
  const t=[a,b,c]; for(const x of t) T[x].push(t);
}
const deg=Array(N).fill(0), pair=Array(N).fill(0), basis=Array(N).fill(0), rows=[];
let nodes=0;
function push(t) {
  let v=0;
  for(const i of t){++deg[i];v|=1<<i;for(const j of t) if(i!==j) pair[i]|=1<<j;}
  rows.push(t);
  while(v){const k=31-Math.clz32(v);if(!basis[k]){basis[k]=v;return k;} v^=basis[k];}
  return -1;
}
function pop(t,k) {
  for(const i of t){--deg[i];for(const j of t) if(i!==j) pair[i]^=1<<j;}
  if(k>=0) basis[k]=0; rows.pop();
}
function visit(rank, old=-1, lo=0) {
  ++nodes;
  if(rows.length===N) throw Error(JSON.stringify(rows));
  const c=deg.findIndex(d=>d<3);
  if(c!==old) lo=0;
  for(let i=lo;i<T[c].length;++i){
    const t=T[c][i];
    if(t.some(x=>deg[x]>=3 || t.some(y=>x!==y && (pair[x]&(1<<y)))))continue;
    const k=push(t), r=rank+Number(k>=0);
    if(r<=MAX_RANK)visit(r,c,i+1);
    pop(t,k);
  }
}
let r=0;
for(const t of [[0,1,2],[3,4,5],[0,3,6]])r+=Number(push(t)>=0);
visit(r);
if(nodes!==367173)throw Error('unexpected search count '+nodes);
console.log({nodes,witnesses:0});
```

This is a fixed-matrix result, not a fully Lean-formalized theorem, an OpenGoat submission, or a circuit separation.
