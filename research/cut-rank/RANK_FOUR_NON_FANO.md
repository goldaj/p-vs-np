# Rank four: 18 incidences without a Fano component

For a fixed subcubic C4-free binary matrix of rank four over GF(2), the maximum is 21 with a Fano component and **18 without one**. The second claim below uses exhaustive small-state verification, not Lean.

Remove zero rows/columns. A degree-one row or column allows one pivot deletion: the rank drops by one and at most three ones disappear. The [rank-three bound](RANK_THREE_ANALYTIC.md) then gives at most 15 ones. A candidate with 19 or more therefore has all degrees between two and three. The [sharp bound](SHARP_SUBCUBIC_CROSSING_BOUND.md) gives at most 21, so each shore has between seven and ten vertices. Duplicate row or column vectors would create a C4, so a rank factorization over GF(2)^4 places each shore in a distinct subset of the 15 nonzero types.

This exhaustive replay found 2,640 candidate row sets with at least seven individually eligible columns. Among all column sets respecting both degrees and all pairwise intersections, there were 120 labeled outputs with at least 19 ones. All had 21; none had 19 or 20. The [equality classification](SHARP_SUBCUBIC_EQUALITY.md) identifies 21 with the Fano component. We deliberately do not filter ranks in the enumeration: every rank-four input is included.

```js
function pop(n) {
  let k = 0;
  while (n) { n &= n - 1; ++k; }
  return k;
}
const adj = Array.from({length: 16}, (_, b) =>
  Array.from({length: 15}, (_, i) => (pop((i+1)&b)%2)<<i)
       .reduce((a,b) => a|b, 0));
const counts = {};
let sets = 0;
for (let A=0; A<1<<15; ++A) {
  if (pop(A)<7 || pop(A)>10) continue;
  const cols = adj.slice(1).map(m => A&m)
    .filter(m => pop(m)>=2 && pop(m)<=3);
  if (cols.length<7) continue;
  ++sets;
  const degree = Array(15).fill(0);
  function visit(chosen, avail, E) {
    if (E+3*avail.length<19 || chosen+avail.length<7) return;
    if (E>=19 && degree.every((d,i)=>!(A&(1<<i)) || d>=2))
      counts[E] = (counts[E] || 0)+1;
    for (let j=0; j<avail.length; ++j) {
      const m = avail[j];
      if (degree.some((d,i)=>d===3 && (m&(1<<i)))) continue;
      for(let i=0;i<15;++i) if(m&(1<<i)) ++degree[i];
      visit(chosen+1, avail.slice(j+1).filter(w=>pop(m&w)<=1), E+pop(m));
      for(let i=0;i<15;++i) if(m&(1<<i)) --degree[i];
    }
  }
  visit(0,cols,0);
}
if (sets!==2640 || JSON.stringify(counts)!=='{"21":120}')
  throw Error(JSON.stringify({sets,counts}));
console.log({sets,counts});
```

For the lower bound, delete a single line row from the Fano incidence matrix. The deleted row lies in the span of the survivors: choose a point outside that line; the four lines not through that point sum to zero (each other point lies on exactly two of the four), and include the deleted line. The rank remains four and 18 ones survive. There is no longer a Fano component.

No OpenGoat submission or circuit separation is claimed.
