# Odd cyclic lengths 61 and 63

The exact cyclic width-four pin minima are **183** and **189**, respectively. The same 3n construction gives the upper bounds; the two-orbit lower-bound criterion and ordered offset enumeration are unchanged.

- At n=61 the fixed walk budget excludes all 571 offset classes (94 short-cycle exclusions).
- At n=63 it excludes 1141 of 1142 classes (313 short-cycle exclusions). The remaining triple is D=(1,2,3) and its only surviving four-position shape is (0,2,57,60). The simple directed cycle consisting of 0,3,…,60 traverses only the +3 offset and lies in one residue class modulo 3. No translate of the surviving shape can lie in it, since the four positions have different residues. This excludes the last class by a deterministic cycle, not by resampling.

The [updated verifier](https://github.com/goldaj/p-vs-np/commit/bf473cfdf22f0889cdf18e2b613d60d03f6d1cb8) implements the final test by requiring that all normalized differences be divisible by gcd(n,d) for each one-offset cycle. The test only removes shapes inconsistent with an actual directed cycle. This is a finite cyclic result, not an unrestricted or Lean-formalized bound; no new OpenGoat submission.
