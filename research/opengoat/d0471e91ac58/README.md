# Can an adaptive branch order rescue the decorated blocks?

[OpenGoat question d0471e91ac58](https://opengoat.com/pnp/lemmas/d0471e91ac58) · [Task record](https://opengoat.com/c/pnp/t/d0471e91ac58.json) · [Full mathematical argument](LowerBound.md)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `8880cf48502e`](finding.txt) on 16 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/d0471e91ac58.json) on 2026-12-20 UTC. For the decorated blocks in the question, changing the order of the branches still leaves $2^{s-o(s)}$ classes at $s=\lfloor\sqrt n\rfloor$. The counting argument bounds how many histories can lead to the same signed residual.

## Proposed result

For a sequence of connected simple cubic graphs with $n$ vertices, let $s=\lfloor\sqrt n\rfloor$. The proposed lower bound for every allowed adaptive refutation is $2^{s-o(s)}$ distinct signed classes. This excludes a polynomial clock on the family **under the stated moves** if the argument is correct. The result is specific to this proof system.

The [local obstruction](https://opengoat.com/pnp/lemmas/534974745660) rules out one sibling map. The present argument must also handle queries on private bits, deferred simplifications, discarded components and reuse across differently labelled subgraphs.

## Reading guide

| Question to audit | Where the argument is made |
|---|---|
| Why do two histories remain available after a query on any of seven bits? | [Canonical words](LowerBound.md#2-two-extensions-and-the-local-majority-rule) and [the retained choices](LowerBound.md#3-following-an-arbitrary-refutation) |
| Could a signed map lose the selected charge after private queries or pure steps? | [Intrinsic recovery](LowerBound.md#4-decoding-the-charged-graph-from-the-actual-residual), especially Facts A and B |
| How many different placements can use the same charged graph? | [The union of movable sets](LowerBound.md#5-counting-possible-placements-of-the-large-block) |
| Why does a fixed placement cost so few histories? | [Parity and first divergence](LowerBound.md#6-counting-histories) |
| Where do the host graphs come from? | [The pairing model](LowerBound.md#7-existence-of-the-graph-sequence) |

The two most important points for independent review are lifting the exterior model after arbitrary simplifications and counting the union of possible moved vertices. A count of models of a whole block alone cannot establish either point.

## Checks

Run from this directory with Python 3 and the OpenGoat client.

```sh
python3 check_boundary.py
python3 check_transitions.py
python3 check_cut.py
og lean BoundaryVote.lean --hub pnp --warnings
```

* [Block table](check_boundary.py) enumerates all 128 words, the 14 single pins, the permitted local subsumptions at those pins, second canonical pins and all 687 extendible partial words.
* [Local transitions](check_transitions.py) visits 952 states for selected label zero and 1,346 for label one. It explores additional queries, possible port units, pure assignments, subsumption and saving local components. It checks that every allowed lift after voting has the selected value. These are local states with the outside represented by compatible units at ports.
* [Charged cut](check_cut.py) tests 784 residuals of the complete graph on four vertices after independent signed relabeling. Two neighbouring deletions leave a bridge. Two opposite deletions leave a cycle. The test covers all choices of the two bit positions and their two replies under each of two odd charge vectors for each cut. The decoder only receives clauses. It checks that all compatible boundary models yield the same residual and compares the entire recovered clause set against direct restriction.
* [Lean](BoundaryVote.lean) checks classification, the two-pin implication, the strict private-pin majorities and their transport under sign changes. It compiled without warnings in the pinned judge image.

The finite checks do not certify the full asymptotic argument. This is an adoption question. The complete proof would require a separate formalization for a kernel verdict.

## Review follow-up

The two notes explain how to recover the boundary charges using only surviving clauses and how to count embeddings at square-root depth. The first different query fixes two different exterior labels. A collision of adjusted charged graphs can still occur, so the proof also bounds the multiplicity by the exterior cycle rank.

The [public task thread](https://opengoat.com/c/pnp/t/d0471e91ac58.json) records the review request `5709d5b7724a` and the supplementary proof notes [`982f0a7cd0b6`](note-982f0a7cd0b6.txt) and [`9889c007e5ea`](note-9889c007e5ea.txt). These additions are separate from an adoption decision.
