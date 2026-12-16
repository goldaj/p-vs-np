// Node.js, no dependencies. Run: node verify_cap_n10.mjs
import assert from "node:assert/strict";
const cubes = [[15,0],[22,1],[41,2],[74,4],[133,8],[48,3],[272,34],[192,12],[288,68],[320,136],[1,50],[2,100],[4,200],[8,145],[16,290],[32,324],[64,392],[128,273],[256,529],[896,16],[512,224]];
const popcount = n => n.toString(2).replaceAll("0", "").length;
assert.equal(cubes.length, 21);
assert.equal(new Set(cubes.map(p => JSON.stringify(p))).size, 21);
const degree = Array(10).fill(0);
for (const [r,z] of cubes) {
  assert(r >= 0 && r < 1024 && z >= 0 && z < 1024);
  assert.equal(r & z, 0);
  assert.equal(popcount(r | z), 4);
  for (let i=0; i<10; i++) degree[i] += ((r|z) >> i) & 1;
}
const uncovered = [];
for (let x=0; x<1024; x++) {
  if (!cubes.some(([r,z]) => (x&r) === r && (x&z) === 0)) uncovered.push(x);
}
assert.deepEqual(uncovered,[0]);
assert.deepEqual(degree,[9,9,9,9,9,9,9,9,9,3]);
console.log({clauses: cubes.length, assignments: 1024, uncovered, degree});
