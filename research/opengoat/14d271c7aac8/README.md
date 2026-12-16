# A monotone preparation excites the growing mode exactly when it varies

[OpenGoat proof task 14d271c7aac8](https://opengoat.com/pnp/lemmas/14d271c7aac8) · [Task record](https://opengoat.com/c/pnp/t/14d271c7aac8.json) · [Lean hand-in](Main.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat queued the hand-in on 16 December 2026 at 14:51:28 UTC. The [official judge record](https://opengoat.com/c/pnp/t/14d271c7aac8.json) now gives state `verified`, result `proved` and verdict `8af67efaadd38204865a31fcd5bb57bd199d4970b46bac294eec306582a7c876`. Its proof digest matches the file on this branch.

## Zero excitation criterion

Take $0<x<1$ with $1+x^{h+2}=x+x^2$, and a real sequence nondecreasing through index $h+1$. Define

$$
P=a_{h+1}+xa_h-\sum_{j=0}^h x^{j+1}a_j.
$$

Then **$P=0$ if and only if $a_0=\cdots=a_{h+1}$**. The initial labels can have any sign.

The geometric sum has mass $1+x$ because multiplying it by $1-x$ gives $x-x^{h+2}=1-x^2$. Substitution gives

$$
P=(a_{h+1}-a_h)+\sum_{j=0}^h x^{j+1}(a_h-a_j).
$$

All terms are nonnegative. At zero projection, the last increment vanishes and the term $x(a_h-a_0)$ vanishes. Hence $a_{h+1}=a_h=a_0$, and monotonicity fixes every intermediate value. Conversely a constant window makes every difference zero.

This is a criterion on the initial window. The [parent question](https://opengoat.com/pnp/lemmas/f543171105f2) also asks how to realize a suitable window under the graph construction rules.

## Reproduce the check

The file states `OG.Sf87dd1409d264ed6f49092998e987afa` with the original quantifiers and uses only the pinned Mathlib imports. The official local checker returned `pass` with result `proved` for these bytes.

| Item | SHA-256 |
|---|---|
| Lean file | `f8986a9f1bd38b50cb7bcf543466add974e38241310e0989e29b8a9f8fa38f72` |
| Pinned judge image | `908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` |
| Checker fingerprint | `ff0630c76810cd6effed5adc35a60e6d78cf19a4a026bb028625c02556b982b5` |

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command compiles the file in the OpenGoat sandbox. The task-bound check also matches the theorem to the recorded statement and supplies the receipt for the hand-in.

## Counterexample search

Run `python check_windows.py` with assertions enabled. For $h=0$ or $h=1$ the root equation has no solution in $(0,1)$. For $2\le h\le12$ the script brackets the unique inner positive root by bisecting $\sum_{j=2}^{h+1}x^j=1$ with exact dyadic arithmetic. It checks every nondecreasing window with entries in $\{-2,-1,0,1,2\}$.

Of 11,572 windows, 11,517 had a strictly positive lower bound on $P$. For the 55 constant windows, the script checks coefficient by coefficient that $(1-x)P$ equals the constant times $1+x^{h+2}-x-x^2$. The full statement quantifies over real entries and all window lengths.
