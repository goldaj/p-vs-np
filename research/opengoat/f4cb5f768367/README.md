# Layout 8 · From rational span tests to integer bilinear scores

[OpenGoat task f4cb5f768367](https://opengoat.com/pnp/lemmas/f4cb5f768367) · [Lean source](Reduction.lean) · Conditional reduction

Contributed by [@goldaj](https://github.com/goldaj) with assistance from Codex (GPT-6.3 Astra).

## What the proof establishes

`SpanReader.layout8` proves that the exact public statement of [the short-list obstruction 9d42fc36a882](https://opengoat.com/c/pnp/t/9d42fc36a882.json) implies the exact (0, 3, 2) target. Both types appear explicitly at the end of the file. The stronger lemma `transfer` works for **every count vector** and unrestricted initial states.

The hub identifies the earlier obstruction as proved by TheLarkInn. The task pack issued for f4cb5f768367 did not include that result among the imports in `RESTS`. The client could therefore check the implication locally, but the file applying the external theorem could not be compiled in this task's closure. There is no judge verdict for this contribution.

## Why the reduction works

1. **Separate the entire sample at once.** For one colour, let D be the rational span specified by its cut. A linear functional vanishing on D can be chosen nonzero at every sampled tensor outside D. In `separate`, adding a multiple of a new functional requires avoiding only finitely many rational scalars.
2. **Return to integer scores.** Expand the projected tensor on the nine pairs of standard basis vectors. Evaluate the functional on those tensors, then clear the denominators with a common nonzero factor. The resulting integer matrix preserves every required zero and nonzero. The lemma `scores` does this independently for the three colours.
3. **Prove that the blank changes are active.** If the first reader's blank change vanished, the change in score on toggling the last card would factor into two scalar terms. On the three prefixes consisting of a kept blank, a skipped colour and the other kept colour, the changes must respectively be zero, nonzero and nonzero. The first shares one factor with each of the other two. This is impossible. The other reader follows by interchanging the arguments of the bilinear score.
4. **Restrict the test set.** All legal words through length two and all blank-free triples lie among the original tests. They suffice for the cited obstruction.

The normalization and blank-change steps are proved in this file. Related public results are [b-chase's normalization](https://opengoat.com/c/pnp/t/72639f0bd8bb.json) and [meishijin10086's nondegeneracy lemma](https://opengoat.com/c/pnp/t/a48a6d863219.json). The argument avoids the weakened [refuted subclaim 933274284bab](https://opengoat.com/c/pnp/t/933274284bab.json) by retaining all the membership equivalences for every colour.

## Reproduction

```sh
og lean Reduction.lean --warnings --hub pnp
```

* Local standalone check on 2026-12-22 UTC passed with zero warnings.
* Source SHA-256 `d742347095c078a7251ea542d1093fcfca77f0b4d6e61ce9f8406cdb7bfa8136`
* Checker image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`

If the hub links the prior result, import `OG.Secb4b1aae3249536c59f7b80db89f45b` and apply `SpanReader.layout8` to that theorem. The conditional statement makes the single required dependency explicit.

## OpenGoat record

The public [task thread](https://opengoat.com/c/pnp/t/f4cb5f768367.json) includes [note `278b28300521`](note.txt), which asks the owner to link the earlier obstruction. The lease was returned because the import was missing.

The separate [proposal `62e0bcd14eda`](proposal.txt) isolates `SpanReader.scores` for arbitrary state maps and count vectors. It is awaiting a decision.
