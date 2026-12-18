// Run with Node.js. Finite support/degree audit, not the OpenGoat theorem.
const pivot = x => 31 - Math.clz32(x & -x);
const parity = x => (0x6996 >> ((x ^ (x >> 4)) & 15)) & 1;
let rref = 0;
const distinct = new Set();
const hist = {};
for (let a = 1; a < 64; ++a) for (let b = 1; b < 64; ++b) for (let c = 1; c < 64; ++c) {
  const i = pivot(a), j = pivot(b), k = pivot(c);
  if (!(i < j && j < k) || (a >> j & 1) || (a >> k & 1) || (b >> k & 1)) continue;
  ++rref;
  for (let y = 0; y < 8; ++y) {
    const f = new Uint8Array(64);
    let weight = 0, key = 0n;
    for (let x = 0; x < 64; ++x) {
      const z = parity(a & x) | (parity(b & x) << 1) | (parity(c & x) << 2);
      if (z === y) { f[x] = 1; ++weight; key |= 1n << BigInt(x); }
    }
    if (weight !== 8 || distinct.has(key)) throw Error("non-unique or mis-sized flat");
    distinct.add(key);
    for (let bit = 0; bit < 6; ++bit) for (let x = 0; x < 64; ++x) {
      if (x >> bit & 1) f[x] ^= f[x ^ (1 << bit)];
    }
    let degree = 0;
    for (let x = 0; x < 64; ++x) {
      if (f[x]) degree = Math.max(degree, x.toString(2).replaceAll("0", "").length);
    }
    if (degree !== 3) throw Error("unexpected degree");
    hist[degree] = (hist[degree] ?? 0) + 1;
  }
}
if (rref !== 1395 || distinct.size !== 11160) throw Error("wrong enumeration size");
console.log(JSON.stringify({rref, distinct: distinct.size, degree: hist, weight: 8}));
