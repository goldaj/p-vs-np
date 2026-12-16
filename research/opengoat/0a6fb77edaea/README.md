# Terminal clauses after one private pin

[OpenGoat survey 0a6fb77edaea](https://opengoat.com/pnp/lemmas/0a6fb77edaea) · [Task record](https://opengoat.com/c/pnp/t/0a6fb77edaea.json) · [Lean proof](PrivatePin.lean) · [Finite enumeration](check_pins.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `407f07809c18`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/0a6fb77edaea.json) records adoption of this finding on 16 December 2026 at 19:12:10 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Exactly one normal form for each pin

A private pin never erases the decorated block in this survey. Every remaining variable still occurs with both signs on at least one intact line. The only possible operation is deletion of a redundant positive clause when bit 5 or 6 is fixed to zero. Neither port undergoes a unit or pure assignment.

The table uses bit position $k$, the proposed value $t$ of the two ports and the pinned bit $b$ of the word $(t,t,t,1-t,1-t,1-t,1-t)$. Each paired support represents **both** its positive and negative clause. Each additional sign applies to the whole clause. Counts are over the six remaining variables in the local block.

| $k$ | $t$ | $b$ | Paired supports | Further terminal clauses | Ports 00 | Ports 11 |
|---:|---:|---:|---|---|---:|---:|
| 3 | 0 | 0 | 145 167 246 257 | +47 +56 +124 | 4 | 0 |
| 3 | 1 | 1 | 145 167 246 257 | −47 −56 +124 | 0 | 5 |
| 4 | 0 | 1 | 167 257 356 | −15 −26 −37 | 4 | 1 |
| 4 | 1 | 0 | 167 257 356 | +15 +26 +37 +12 | 0 | 4 |
| 5 | 0 | 1 | 167 246 347 | −14 −27 −36 +124 | 3 | 1 |
| 5 | 1 | 0 | 167 246 347 | +14 +27 +36 | 1 | 4 |
| 6 | 0 | 1 | 145 257 347 | −17 −24 −35 +124 | 3 | 1 |
| 6 | 1 | 0 | 145 257 347 | +17 +24 +35 | 1 | 4 |
| 7 | 0 | 1 | 145 246 356 | −16 −25 −34 +124 | 3 | 1 |
| 7 | 1 | 0 | 145 246 356 | +16 +25 +34 +124 | 1 | 4 |

There are no models with ports 01 or 10. A split of two zeros and two ones on bits 4 through 7 would give a perfect matching with one constant pair of each colour. These two pairs require opposite values at their common third bit. Otherwise the majority on bits 4 through 7 forces all of 1, 2 and 3 to its opposite. At most one of 4 through 7 can differ from the majority. The positive clause 124 supplies the remaining restriction.

In the [matching problem](https://opengoat.com/pnp/lemmas/cd4ad673eedf) the four clauses on a vertex support forbid one parity class. They contain no complementary pair. Each pinned block gives a connected family of paired ternary supports on six variables. The two variables of this family also occurring on four-clause vertex supports are exactly the ports. Signed variable permutations preserve this test.

## Verification

```sh
og lean PrivatePin.lean --hub pnp --warnings
python check_pins.py
```

The standalone Lean file compiled without warnings in the pinned judge image. The theorem `PrivatePin.uniqueTerminal` verifies the terminal clause lists for all orders of the three local operations. The two outside parity supports cannot create cross-subsumption, as each shares at most one variable with the block and the shortest clauses here have length two.

The Python program separately enumerates all 64 assignments for every pin, both before and after the allowed moves. It checks port recovery with all four choices of outside charges, and separately tests 2,560 local sign changes and 28,800 permutations. These counts and the identification argument lie outside the Lean theorem. The hub evaluates the survey by adoption.
