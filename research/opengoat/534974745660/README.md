# Signed matching fails on the two simplified decorated blocks

[OpenGoat question 534974745660](https://opengoat.com/pnp/lemmas/534974745660) · [Task record](https://opengoat.com/c/pnp/t/534974745660.json) · [Python audit](check_decorated.py) · [Lean word classification](Block.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `db237134ad8a`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/534974745660.json) records adoption of this finding on 16 December 2026 at 17:12:39 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

**Neither terminal formula is a signed renaming of the other.** They have different numbers of binary clauses. Both retain all six free variables. Their satisfying assignments also differ in number, even before simplification.

## The only possible simplification

Start with the paired clauses on `145, 167, 246, 257, 347, 356` from the [base block](https://opengoat.com/pnp/lemmas/34c8538a4929). Add the [decoration](https://opengoat.com/pnp/lemmas/d0471e91ac58) `+124`. Here `+` means that every literal is positive, `-` that every literal is negative, and `±` that both clauses occur.

| Port 1 | Terminal binaries | Terminal ternaries | Satisfying words on 2 through 7 |
|---|---|---|---|
| 0 | `+45 +67 +24` | `-246 ±257 ±347 ±356` | `001011 001101 001110 001111` |
| 1 | `-45 -67` | `±246 ±257 ±347 ±356` | `110000 110001 110010 110100 111000` |

With port 1 set to zero, `+24` subsumes `+246`. No other binary clause is contained in a ternary clause with matching signs. With port 1 set to one there is no subsumption. In both cases each unfixed variable occurs with both signs before and after the allowed deletion. No unit or pure literal can be chosen. Every legal order reaches the table above.

## Extension counts and signs

Points 1, 2 and 3 label the three perfect matchings on points 4 through 7. A two-against-two split of those four bits makes the two pairs in one matching constant with opposite values. The shared label would have to take both values. Otherwise each matching contains a majority pair, forcing all three labels to agree and to oppose the majority. These assignments also suffice for the six paired triples.

Given the common port bit, either none or exactly one of the four other points has that bit. The decoration removes just one of these five possibilities when port 1 is zero, the one with bit 4 equal to zero. No multiplicity is lost to simplification.

* In the zero branch the binary graph consists of the path `2-4-5`, the edge `6-7` and the isolated vertex 3. Total occurrences distinguish the two path ends and the two ends of the edge. Binary clauses fix every sign except that of 3, which is fixed by `±347`. Only the identity remains.
* In the one branch the negative binaries select the matching `45,67`. Its eight permutations extend uniquely to points 2 and 3 by permuting the two remaining matchings. All signs are fixed, first by the binary clauses and then by the paired triples.

The local sibling map fails even if the image of port 2 is left unrestricted. The result gives no lower bound for global maps, different branching orders or component splitting.

## Reproduce

```sh
python3 check_decorated.py
og lean Block.lean --hub pnp --warnings
```

The Python audit explores legal moves, compares both sets of words before and after simplification and tests all $6!\,2^6=46{,}080$ signed maps per source formula. The independent Lean file proves the semantic classification and both counts by finite Boolean cases. It compiled without warnings in the pinned judge image. The signed automorphism argument and the classification of legal moves are given above.
