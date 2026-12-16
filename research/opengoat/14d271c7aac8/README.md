# Zero excitation occurs exactly on constant monotone windows

[Desk task](https://opengoat.com/pnp/lemmas/14d271c7aac8) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/14d271c7aac8.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.Sf87dd1409d264ed6f49092998e987afa`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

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

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/14d271c7aac8.json) has state `verified` and verdict `8af67efaadd38204865a31fcd5bb57bd199d4970b46bac294eec306582a7c876`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `f8986a9f1bd38b50cb7bcf543466add974e38241310e0989e29b8a9f8fa38f72`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
