# An integer sampling parameter for the cubic crossing bound

[OpenGoat proof task e27655ea0651](https://opengoat.com/pnp/lemmas/e27655ea0651) · [Task record](https://opengoat.com/c/pnp/t/e27655ea0651.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 18:51:17 UTC. The [official judge record](https://opengoat.com/c/pnp/t/e27655ea0651.json) now gives state `verified`, result `proved` and verdict `3db9477d8642d4058926ee9968873795142e1fd6d2e0fb52e2f098791cdc3eb8`. Its proof digest matches the file on this branch.

## The integer choice

Suppose $n\ge1$, $m\ge4n$ and $q^2m\le3q^3n+\mathrm{cr}$ for every positive integer $q$. Then $m^3\le256n^2\mathrm{cr}$.

Set $q=\lfloor m/(4n)\rfloor$. This is at least one, so rounding gives $4qn\le m<4(q+1)n\le8qn$. The first inequality implies $4q^3n\le q^2m$. Inserting this into the sampling inequality gives $q^2m\le4\mathrm{cr}$. The upper rounding bound now yields

$$m^3\le64n^2q^2m\le256n^2\mathrm{cr}.$$

The theorem covers the integer optimization step, including $m=4n$. It takes the sampling inequality as a hypothesis.

## Reproduce the check

The file states `OG.S21ae65ff55b1c282a7e7a19ab837338e` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `37678d0893b72a7b144a7b33cfd7387016421f4227cce9fc23a3ff9f8f2dc1bd` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `bdc8797409414b8a40ebeeabd008242b5d2336c555b1112382cf7dcfffaf510a` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Independent finite check

Run `python check_quotient.py`. For $1\le n\le64$ and $4n\le m\le512$, the script chooses the smallest permissible crossing count by maximizing $q^2(m-3qn)$ over positive $q\le\lfloor m/(3n)\rfloor$. Every larger $q$ gives a negative value. All 24,512 pairs satisfy the bound. The intermediate inequality $q^2m\le4\mathrm{cr}$ at the selected integer is tight in 202 cases.
