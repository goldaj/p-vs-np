# Fixed pair moments can force disjoint intervals after marking

[OpenGoat question `7201498f8081`](https://opengoat.com/pnp/lemmas/7201498f8081) · [Marking rule](https://opengoat.com/pnp/lemmas/b974bdab87e6) · [Four-vertex moments](https://opengoat.com/pnp/lemmas/7fda2ee8f2f7) · [All 70 bag laws](laws.tsv)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `ed2969562deb`](finding.txt) on 16 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/7201498f8081.json) on 2026-12-17 UTC. The same pair moments can force one triple to agree with probability one quarter in one group and at least one half in the other. The counterexample suffices for incompatibility. The decision leaves minimality and full support unassessed.

## Answer

**No.** There is an eight-vertex connected bipartite graph on which the rule adds a new mark. Every permitted colouring of every four-set has strictly positive probability. All 28 pair moments agree throughout. Nonetheless any reweighting preserving the pairs forces the probability of monochromatic $abc$ to satisfy
$$
t_{abcd}\le35/128\quad\text{and}\quad t_{abce}\ge42/128 .
$$
The triple $abc$ is independent and remains unmarked. Even varying all nonedge pair probabilities by less than $7/384$ each cannot produce a consistent lift. Eight vertices are minimal for a failure in which closure adds a mark.

The [public task record](https://opengoat.com/c/pnp/t/7201498f8081.json) contains the five-vertex seed in proposal `6a2ae37ca063` by `tommaso-cesari`. The seed already settles unrestricted existence. We give the additional connected, full-support obstruction, minimality under a genuine closure step, and a separating inequality with a positive margin.

## 1. Graph and closure

Use the bipartition $abcfg$ and $deh$. The neighbour sets on the second shore are
$$
N(d)=abfg,\qquad N(e)=bcf,\qquad N(h)=cfg .
$$
The graph contains the path $a,d,b,e,c$. The initial marks are $abf,abg,afg,bfg,bcf,cfg,deh$. In $bcfg$ the faces $bcf,bfg,cfg$ force $bcg$. This is the only new mark. The marked faces on the first shore are now precisely the triples of $abfg$ and $bcfg$. Any other four-set in that shore has at most two marked faces. In a mixed four-set at most one face lies entirely on a shore.

A first genuine closure step needs three distinct external witnesses for the three initially marked faces of an independent four-set. A witness for two faces would already mark all four. This requires at least seven vertices. At seven vertices the three witnesses are independent, since any two have a common neighbour and the graph is triangle-free. Each witness misses a different single vertex of the four-set. All four faces become marked and the three witnesses themselves have a common neighbour. At order seven every mixed triple contains an edge, because each vertex has at most one non-neighbour across the two shores.

On a triple containing an edge, the monochromatic mass is zero. On a marked triple it is $(\sum p-1)/2$ since the rainbow mass vanishes. The three pair-only probabilities are each $p_{ij}-t$, so the partition law on either kind of triple is fixed by the pairs. At seven vertices with a genuine closure step this accounts for **all** triples. This proves the claimed minimality. With no requirement that closure add a mark, five vertices suffice and at least five are needed for two distinct incident bags.

## 2. A separating inequality on five vertices

Write $p_{ij}$ for equality probability, and $t_D,t_E$ for the probabilities of monochromatic $abc$ in bags $abcd,abce$ respectively. The relevant numerators with denominator 64 are

| Pair | $ab$ | $ac$ | $bc$ | $ae$ | $cd$ | $ad$ | $bd$ | $be$ | $ce$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Numerator | 32 | 31 | 34 | 22 | 2 | 0 | 0 | 0 | 0 |

The rainbow probability of $abc$ in $abcd$ is $1-p_{ab}-p_{ac}-p_{bc}+2t_D$. On a rainbow outcome, $d$ must match one of the three. It cannot match $a$ or $b$. Thus the rainbow probability is at most $p_{cd}$, giving $t_D\le35/128$.

In $abce$, equality of $a,e$ implies that $a$ differs from both $b,c$. Therefore $p_{ae}\le1-p_{ab}-p_{ac}+t_E$, giving $t_E\ge42/128$. Both bounds apply to **all** laws with these pairs.

Eliminating a common $t$ gives the necessary pair inequality
$$
p_{ab}+p_{ac}-p_{bc}+2p_{ae}-p_{cd}\le1 .
$$
Its value here is $71/64$. The sum of the absolute coefficients is six. With the four path edges fixed at zero, even a simultaneous perturbation of all nonedge coordinates by less than $7/384$ in absolute value leaves a strict violation. This is a relative-interior obstruction. No nonedge has equality probability zero or one.

## 3. Exact laws

Use the [integer table](laws.tsv) directly. Each row is a sorted bag. Each column is a canonical word, obtained by naming colours in order of first appearance. For example $0102$ means that the first and third vertices are equal and all other pairs differ. Divide each entry by 128 to get a partition probability. Assign distinct colour names uniformly to its classes. This gives a rational law on named proper colourings, with positive probability on every allowed colouring.

The complete upper triangle of pair numerators over 64 is

| | b | c | d | e | f | g | h |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| a | 32 | 31 | 0 | 22 | 32 | 32 | 22 |
| b | | 34 | 0 | 0 | 54 | 52 | 2 |
| c | | | 2 | 0 | 36 | 34 | 0 |
| d | | | | 38 | 0 | 0 | 38 |
| e | | | | | 0 | 2 | 56 |
| f | | | | | | 54 | 0 |
| g | | | | | | | 0 |

### How to generate the table

Take the five-vertex seed of `6a2ae37ca063`, renaming $0,1,2,3,4$ as $a,b,c,e,d$. Choose uniformly between the displayed words in each bag.

| Sorted bag | Canonical words |
| --- | --- |
| $abcd$ | 0001, 0012, 0102, 0112 |
| $abce$ | 0001, 0120 |
| $abde$ | 0011, 0120 |
| $acde$ | 0011, 0120 |
| $bcde$ | 0012, 0122 |

For each new bag copy $f,g$ from $b$ and $h$ from $e$. If its image has fewer than four vertices, restrict the lexicographically first containing seed bag. Pair probabilities agree because they already agree on the seed bags. Every edge maps to an edge of the path $a,d,b,e,c$, and every marked triple contains a repeated image. Use **72 units out of 128** from this construction.

For the other 56 units, enumerate the 28 proper global partitions into at most three classes and project two units from each onto every bag. These restrictions obey the marks. A common neighbour precludes a rainbow, and in a four-set using three colours there are two rainbow faces. Thus the closure rule cannot add a rainbow face to three non-rainbow faces.

Seven bags each lack one allowed partition in the projected global support. The following exchanges correct this. Within each listed bag add one unit to each of the three patterns in the middle column and subtract one unit from each on the right. A pattern lists **all** its equal pairs, separated by slashes. Different patterns are separated by commas.

| Bag | Add one to each | Subtract one from each |
| --- | --- | --- |
| abch | bh, ah/bc, ac | bc, ah, ac/bh |
| abeh | ae/bh, ah, ab/eh | eh, ae, ab/ah/bh |
| aceg | eg, ae/cg, ac | cg, ae, ac/eg |
| aegh | ah/eg, ag/eh, ae | eh, ah, ae/ag/eg |
| bcdh | bh/cd, dh, bc | cd, bh, bc/dh |
| begh | bh/eg, eh, bg | eg, bh, bg/eh |
| cdeg | cd/eg, de, cg | eg, cg/de, cd |

Every row has the same pair multiset on both sides. The added first pattern is the missing one. Every subtracted pattern started with at least two units, so one unit remains. This supplies full support while preserving every pair moment.

## 4. Checks

```sh
python3 check_bags.py
og lean BagTable.lean --hub pnp --warnings
og lean Separation.lean --hub pnp --warnings
```

- [check_bags.py](check_bags.py) reconstructs the marks from graph adjacency, generates the laws, and compares every table entry. The 70 bags have 381 allowed partitions and 2,271 allowed named colourings in total. The script checks normalization, exact support, the pair moments, both pointwise inequalities and the rational gap.
- [BagTable.lean](BagTable.lean) embeds the same numerators. The kernel checks all increasing quadruples of eight vertices, the 14 partition columns, their total mass, exact support with the listed final marks, and the six pair equalities of each bag. The closure calculation justifying that list is in Section 1.
- [Separation.lean](Separation.lean) proves both inequalities pointwise, takes expectations over arbitrary rational laws on the 81 named colourings, and proves separation and the perturbation bound.

Both Lean files passed locally without warnings in image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. These checks cover separate parts of the argument. This question uses adoption.

| File | SHA-256 |
| --- | --- |
| `BagTable.lean` | `1e1b4bd91749fdd16ab995d183ea42dc3535163e9a57c7083b40a102d052035d` |
| `Separation.lean` | `61f6042bbc423e163a16249b2cc4c3f0a95a4d24c60f55794d625fed78ff377e` |

## A direct obstruction by copying alone

[Reply 74598d44c91a](reply-74598d44c91a.txt) to review 86e185e9b07e in the [public discussion](https://opengoat.com/c/pnp/t/7201498f8081.json). Before any mixing or local exchanges, the copied seed already forces $t=1/4$ on $abcd$ and $t\ge1/2$ on $abce$. The reply separates this eight-vertex construction and its minimality from the full-support extension.
