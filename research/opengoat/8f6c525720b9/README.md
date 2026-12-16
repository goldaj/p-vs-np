# Arbitrary selector ties still force an exponential search

[OpenGoat question 8f6c525720b9](https://opengoat.com/pnp/lemmas/8f6c525720b9) · [Task record](https://opengoat.com/c/pnp/t/8f6c525720b9.json) · [Decoder](check_partial.py) · [Lean trace lemmas](SelectorSearch.lean)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `082c2f54046e`](finding.txt) on 16 December 2026. A decision is pending at this snapshot.

## Two counts

For odd $n\ge5$, there are $3^n$ signed classes as each selector ranges independently over unset, zero and one. A single run from an empty cache visits exactly $2^{n+1}-1$ of those classes through the last selector. Choices among tied selectors may depend on all earlier answers. The proof uses the maximum paired-triple incidence priority of [the parent question](https://opengoat.com/pnp/lemmas/e2df6322227c).

The [complete-word calculation](https://opengoat.com/pnp/lemmas/709283727c45) treated the last level. Here unset selectors create more paired supports crossing the boundary of the ring. Distinguishing those supports from the tag is essential.

## Residuals before the last selector

Use $m=16n$ ring positions with indices modulo $m$. Each fixed selector leaves eight binaries on consecutive disjoint pairs, all positive at zero and all negative at one. A remaining ternary never contains one of these pairs. The clauses are distinct and non-tautological. No unit, pure or subsumption step applies. The ring is connected via steps two and five, the tag joins it to the core, and every free selector touches it. In each core block, point four meets all other points. The joins connect the blocks cyclically.

Every variable meets a pair of complementary monochromatic clauses. On the given input this prevents even a nonempty restriction of a constant assignment from satisfying every clause it touches. Majority with ties true is constant true since the ring positions have a positive surplus of at least two and the other variables balance.

A free selector belongs to eight paired triple supports. A ring point belongs to three cyclic paired supports, at most one tag and at most one free selector support. A core point belongs to at most four paired supports. The priority therefore selects a free selector whenever one remains.

## Reconstructing the ring in a signed class

1. A signed map preserves the property that a ternary has its literalwise complement present. The unpaired ternaries are precisely the positive supports $\{j,j+3,j+6\}$. They locate the ring and determine its positive orientation at each variable.
2. Count the occurrences of each ring pair within these ternaries. The pairs occurring twice are exactly the step-three edges. Among paired supports with exactly two ring points, the tag is the only one whose ring pair occurs twice in the unpaired ternaries. This recovers $\{0,3\}$. Every free selector uses consecutive pairs.
3. For each $\{i,i+3\}$ the unique completion by a paired support wholly on the ring is $i-2$, from offsets $\{0,2,5\}$. Write $\phi$ for the ring permutation and $D(i)=\phi(i)-i$ modulo $m$. The image edge runs forward or backward. In the forward case the images of $i+3,i-2$ are $\phi(i)+3,\phi(i)-2$. In the backward case they are $\phi(i)-3,\phi(i)-5$.
4. Follow $+3,-2,+3,-2,-2$ from any $i$. The drops in $D$ along these edges are represented by nonnegative integers bounded by $6,3,6,3,3$. Their sum is a multiple of $m$ because the walk closes. It is at most $21<m$, so every drop is zero. The first two steps visit $i+1$. Thus $D$ is constant, including when $3$ divides $n$.
5. The only translation preserving $\{0,3\}$ is the identity. Read each block of 16 recovered positions. Every disjoint consecutive pair in the block shows either paired ternaries with its free selector or one binary revealing the assigned bit.

This argument recovers the partial word even after arbitrary signed renaming and clause reordering.

## Why an execution cannot skip a prefix

In a two-colouring of seven points, at least nine pairs have equal colours. If every Fano line were mixed, each would contribute just one such pair, for seven in total. Each pair belongs to exactly one line. Thus the six required mixed lines in a block force its omitted line to be constant. The joins require alternating block colours on an odd cycle. The core is inconsistent and remains present at every selector prefix, so both children are required.

At the first divergence of two paths the **same** selector receives opposite answers. Later decisions preserve that disagreement even if subsequent pivots differ. An ancestor has more occurring variables than its descendants. At depth $k\le n$ there are $24n-k$ variables. Below a completed word the first further branch removes at least one of the $23n$ remaining variables, and no permitted simplification adds one. A call from below the frontier therefore cannot match any selector prefix. There is no cache hit through depth $n$, giving the full sum $\sum_{k=0}^n2^k$.

The lower bound concerns this priority. Other branching rules may use the inconsistent core directly.

## Reproduction and scope

```sh
python3 check_partial.py
og lean SelectorSearch.lean --hub pnp --warnings
```

| $n$ | Words reconstructed after signed relabeling | Adaptive trace nodes | Frontier |
|---:|---:|---:|---:|
| 5 | 243, exhaustive | 63 | 32 |
| 7 | 2,187, exhaustive | 255 | 128 |
| 9 | 1,023, one adaptive trace | 1,023 | 512 |

The decoder locates the tag, tries both orders, and propagates possible ring labels using step-three adjacency and the paired completions. It receives only the scrambled clauses. Each word gets one reproducible signed relabeling. The universal claim about all maps follows from the proof above.

The Lean file proves that a binary trace branching on a fresh coordinate at each node, while preserving earlier decisions, has no repeated words. Any key that determines the word keeps all $2^{n+1}-1$ nodes distinct. The file also proves the support-size separation. It compiled without warnings in the pinned judge image. The formula analysis identifying the actual trace and keys is given in this note.
