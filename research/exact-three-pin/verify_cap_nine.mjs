// Node.js, no dependencies. Run: node verify_cap_nine.mjs
import assert from "node:assert/strict";
const cubes = [[15,0],[22,1],[41,2],[74,4],[133,8],[48,3],[384,17],[272,34],[192,12],[288,68],[320,136],[1,50],[2,100],[4,200],[8,145],[16,290],[32,324],[64,392],[128,273],[256,112]];
const popcount = n => n.toString(2).replaceAll("0", "").length;
assert.equal(cubes.length, 20);
assert.equal(new Set(cubes.map(p => JSON.stringify(p))).size, 20);
const degree = Array(9).fill(0);
for (const [r,z] of cubes) {
  assert(r >= 0 && r < 512 && z >= 0 && z < 512);
  assert.equal(r & z, 0);
  assert.equal(popcount(r | z), 4);
  for (let i=0; i<9; i++) degree[i] += ((r|z) >> i) & 1;
}
const uncovered = [];
for (let x=0; x<512; x++) {
  if (!cubes.some(([r,z]) => (x&r) === r && (x&z) === 0)) uncovered.push(x);
}
assert.deepEqual(uncovered,[0]);
assert.deepEqual(degree,[9,9,9,9,9,9,9,8,9]);
console.log({clauses: cubes.length, assignments: 512, uncovered, degree});
