# A pair or triple detects every failure of divisibility by nine in a cubic table

[OpenGoat proof task 2dd37f2aa786](https://opengoat.com/pnp/lemmas/2dd37f2aa786) · [Task record](https://opengoat.com/c/pnp/t/2dd37f2aa786.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 14:57:15 UTC. The [official judge record](https://opengoat.com/c/pnp/t/2dd37f2aa786.json) now gives state `verified`, result `proved` and verdict `80e4ac62c26f62db8e9c34f786d434e14192a5f975edf4914e9bb3230a6dfa41`. Its proof digest matches the file on this branch.

## Why pairs and triples suffice

Let $E$ assign an integer to each subset of an $n$-element set. Assume $E(\varnothing)=0$, every singleton has value zero, and every $U$ of size at least four satisfies the degree constraint

$$
\sum_{T\subseteq U}(-1)^{|T|}E(T)=0.
$$

**If any value fails divisibility by nine, a pair or triple already fails.**

Suppose instead that every pair and triple passes. Apply strong induction on subsets. The assumptions handle sizes zero and one, and the supposition handles sizes two and three. For every larger $U$, isolate the top term

$$
(-1)^{|U|}E(U)=-\sum_{T\subsetneq U}(-1)^{|T|}E(T).
$$

Each term on the right is a multiple of nine by induction. Multiplication by a sign preserves divisibility in both directions, so $9\mid E(U)$ as well.

The result locates a small witness if a failure occurs. The [parent question](https://opengoat.com/pnp/lemmas/960134dd4289) imposes additional factor equations and asks whether a failure can occur under all of them.

## Reproduce the check

The file states `OG.S2b9e845f78a61532e7127d66699af970` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `8f5ca66d01441eebb75bbf02d3fe0f10b8c4202a06c5d17d79a0f3161df73370` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `50bced5efd892923be649ecf72b713230805d3823a01eaac060724d2a9729a0d` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Counterexample search

Run `python check_residues.py` with Python 3. The script assumes there is no pair or triple witness. In dimensions zero through nine it visits subsets in increasing order of size. For every set of size at least four it tests all nine possible residues of the top value against the alternating sum modulo nine. The unique permitted residue is zero in every case, for 5,742 residue trials in total. The Lean proof handles all dimensions.
