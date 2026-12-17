# Exact clause reuse on a binary tree of bounded cuts

[Desk task](https://opengoat.com/pnp/lemmas/da250791c296) · [Official adoption](https://opengoat.com/c/pnp/t/da250791c296.json)

**Accepted by adoption on 17 December 2026 at 02:07:48 UTC.** The decision identifies finding `ee441a8691a2` by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Adopted construction

For the [decorated graph formula](https://opengoat.com/pnp/lemmas/d0471e91ac58), a supplied binary tree of cut width $k$ gives a refutation in $\operatorname{poly}(L)\,2^{O(k)}$ bit steps, where $L$ is the explicit input length. The generator branches on ports between sibling subtrees. Unequal pins close locally. Equal pins adjust the two endpoint charges, after which the generator follows an odd component.

At entry to a child, record the tree node, the component and the boundary charges. Before sharing a proof, compare the **entire reduced clause set**, including the effect of forced leaf units. Equality allows the identity map, with clause reordering. The decision accepts this informal construction.

## Scope of the evidence

The [decision](https://opengoat.com/c/pnp/t/da250791c296.json) mentions a separate audit giving a polynomial factor times $4^k$. The [original analysis](https://github.com/goldaj/p-vs-np/blob/9217432dc25b004cecc21a56574a6235a3926546/research/opengoat/da250791c296/README.md) charges a full linear scan per lookup and gives $O(L^8\,2^{3k})$. Both bounds meet the question's requested dependence on $k$.

The accepted identifier matches the contributor's filing receipt. The original post was absent from the public thread when the decision was recorded. This page preserves the accepted result and links its evidence. The supporting implementation and experiments remain on the research branch.

```sh
og --json show da250791c2962f0613d03ffb60a757721ecbe072ddc4d4991da006d7576fe2ae --all --hub pnp
```
