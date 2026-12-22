# One private rim decision still costs at least 2^m residual classes

[OpenGoat question 66287fd85f57](https://opengoat.com/pnp/lemmas/66287fd85f57) · [Task and discussion](https://opengoat.com/c/pnp/t/66287fd85f57.json) · [Chord rule](https://opengoat.com/pnp/lemmas/51800ae46add) · [Decorated blocks](https://opengoat.com/pnp/lemmas/d0471e91ac58)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `bc30d71d6cff`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/66287fd85f57.json) on 2026-12-20 UTC. Under the specified chord rule, allowing one extra private rim query on each unfolded path still leaves at least $2^m$ classes for $m\ge5$. The response fixes the extra bit according to its position and recovers the chord decisions from the residual.

**Yes.** For $m\ge5$ at least **$2^m$ distinct signed-isomorphism classes of visited residual formulas** are necessary. The extra private decision may depend on the entire history. It can be omitted on some paths. Cache hits may occur between the two chord pins and before subsumption.

The useful asymmetry is that the refutation has to supply **both** children of any optional private decision. For the lower bound we follow only the child with value **zero at position 4 and one everywhere else**. In these children a signed match to *any* other allowed pin cannot flip even one port. This addresses the genuine double flips between other pin choices observed in the [separate audit](https://opengoat.com/pnp/lemmas/ec296705f685).

## 1. Local calculation and a choice of child

Use the cycle on $2m$ vertices, one chord per antipodal pair and charge one at vertex 0 only. Each vertex forbids the four port triples of incorrect parity. In each edge block the ports are positions 1 and 2. There are paired positive and negative ternaries on $145,167,246,257,347,356$ and an extra positive clause on $124$.

The ports agree in every block model. On bits $4,5,6,7$ a two-two split gives a perfect matching of two opposite monochromatic pairs, which require opposite values at their common third position. Otherwise all three matchings have a pair of the majority colour, forcing positions $1,2,3$ to the opposite colour. Both equal port values $t$ extend, for example by $(t,t,t,1-t,1-t,1-t,1-t)$.

For an actual bit $b$ fixed in position $k$, use the internal signature $(B,N_{00},N_{11})$ of the remaining six-variable block. Here $B$ counts its binary clauses and $N_{tt}$ counts its internal models with both ports equal to $t$. Ignore all exterior vertex constraints **only when counting these local models**.

| Position | Pin 0 | Pin 1 | Child followed |
| --- | --- | --- | --- |
| 3 | (2,4,0) | **(2,0,5)** | 1 |
| 4 | **(4,0,4)** | (3,4,1) | 0 |
| 5 | (3,1,4) | **(3,3,1)** | 1 |
| 6 | (3,1,4) | **(3,3,1)** | 1 |
| 7 | (3,1,4) | **(3,3,1)** | 1 |

One can reproduce each entry by testing the 16 settings of the four other private positions at each port pair. [PortSigns.lean](PortSigns.lean) checks the counts directly from the six nonconstant-triple constraints and the extra clause. The calculation agrees with the [earlier pin table](https://opengoat.com/pnp/lemmas/0a6fb77edaea), translated to the actual bit.

**Both signs persist in the actual formula.** Every remaining variable belongs to an intact complementary pair. These pairs connect all six variables. No unit or pure step arises. At positions 5 or 6 pinned to zero, $+14$ or $+24$ can subsume $+124$. This removes a redundant ternary and leaves the signature unchanged. These are the only local deletions. The vertex constraints at each endpoint consist of either the original four ternaries or the two binary parity clauses after its chord port was set. In either case both signs occur on each rim port. Such a constraint shares at most one variable with any one block clause. Distinct vertices use distinct ports. No cross-subsumption is possible. This proves persistence recursively through later chord decisions and in either order of simplification.

A signed map carrying the two ports to the two target ports gives a bijection of local models. Since support is nonempty and contained in $\{00,11\}$ on both sides, the two port flips must agree. Flipping both interchanges $N_{00}$ and $N_{11}$ and preserves $B$, even if the ports are swapped. **No reverse of a bold signature occurs anywhere in the table.** In particular $(4,0,4)$ cannot match $(2,4,0)$ by a double flip. This test remains valid through any chain of signed matches, including a change to another representative.

## 2. Finding the ports without relying on labels

Restrict attention to the linked cycle component. Follow both possible first answers on a fresh chord and only its equal second answer. At an optional private rim decision follow the bold choice. This selects paths in the actual unfolding of the DAG.

Take ternaries that occur with their literalwise opposite. Join their variable supports by intersection and keep the resulting components on at least six variables. Vertex constraints contribute no such ternary since complementation of a triple changes parity. Every ternary under restriction was already a ternary in the input.

* Seven variables identify an untouched block. In a map between two such blocks all sign flips agree along each paired support and hence throughout the block. The unique unpaired internal ternary $+124$ fixes this common flip to zero in the original conventions.
* A private rim pin leaves six variables in one paired component. The same holds for a chord pinned at just one port. For instance, after pinning port 1 the lines avoiding it are $246,257,347,356$. Even if $+24$ subsumes $+246$, the last three pairs cover and connect all six variables. For pinning port 2 use the block symmetry $(1\,2)(5\,6)$. All variables keep both signs. The remaining port has a unique forced value in the local models, equal to the first pin, regardless of subsumption.
* A chord pinned at both ports has at most five private variables left. With equal pins the detached part is satisfiable. Keeping it, simplifying it or discarding it has no effect on the recognition test.

Group crossing clauses that meet at least two of the retained components by full variable support. These are exactly the vertex groups. Both rim ports remain at every vertex, so no group goes missing. The variables of a component occurring at these groups are precisely its surviving ports. Among six-variable components, **two** incident groups identify the private rim pin, **one** identifies the pending chord. This justifies applying the signature test to the internal clauses recovered from a signed image.

For comparison only, substitute the unique forced value of a pending port into its vertex group. A signed map transports the forced bit and its literal occurrences together. This gives the same adjusted vertex charge in either representation. This is a way to read a residual, with no extra propagation rule. All other surviving port coordinates now match without flips by Section 1.

We recover a graph $G$ with charges, consisting of the full rim and $r$ untouched chords. The trivalent vertices indicate their endpoints. We also know whether one second pin is pending, denoted by $p\in\{0,1\}$. In particular the number of paired components on at least six variables is

$$
2m+r+p.
$$

This identifies the phase and rank even when a private decision changes the number of *seven*-variable blocks.

## 3. Why other proof phases cannot replace these paths

With equal pins, summing all vertex equations gives a contradiction since each block enforces port equality and the total charge is odd. The pending forced value counts as the equal second pin in this argument. The linked component is connected and unsatisfiable, and all detached parts are satisfiable. No local simplifying move closes the linked component in the phase under consideration.

On the unequal side of a chord, the linked component instead has even adjusted total charge. Choose equal values on all remaining chords. The rim equations then have two complementary solutions, obtained by choosing the initial rim bit and walking around the cycle. If one rim block was pinned, choose the solution giving a supported bit there, which exists by the table. All blocks extend. Thus an unequal branch can refute only a detached inconsistent piece on at most five variables. A signed match cannot move a large connected unsatisfiable component there.

Before the last second pin there are more than $2m$ paired components of size at least six. After the last chord there are at most $2m$ and the number cannot subsequently increase. Each original block has only seven variables, and restricting clauses can neither create new ternary supports nor split one block into two components of size at least six. Therefore a preterminal match cannot jump to a later unrestricted rim proof. We count the actual entry to the last whole layer before any subsequent rim work.

## 4. Transporting completions through a cache hit

A completion chooses equal pins on every untouched chord and uses the forced pending bit. Its type is the cyclic sequence of adjusted vertex charges modulo rotations and reflections. There are at most $2^r$ types for a fixed representative. A private pin does not enter the charge word at all. The child selected in Section 1 preserves the entire set of words.

The recovery above puts us in the setting of the [rim-exchange argument](https://opengoat.com/pnp/lemmas/8940c99734ed). For clarity, here are the steps that allow the **last** chord layers to be counted.

For $r=0$ the rim is $G$. For $r=1$ the chord is the unit path among three paths of lengths $1,m,m$. Otherwise compress degree-two paths, retaining lengths. The result is a $2r$-cycle with antipodal chords and opposite rim paths of equal length. For $r\ge4$, at each vertex only the chord neighbour shares a second common neighbour with each of the other two neighbours. Thus the chord matching is determined.

For $r=2$ the graph is $K_4$ and a different chord matching takes two opposite unit rim edges. For $r=3$ it is $K_{3,3}$. A disjoint new chord matching must alternate around the old rim, forcing one of each opposite pair of lengths to be one, hence all to be one and $m=3$. Two common matching edges imply the third. With one common chord, label it $03$ in cyclic order $012345$. The remaining new chords must be $12,45$, again opposite unit rim edges.

In each possible exchange the two common paths contain $m$ vertices apiece. The two traversals have charge words $(P,Q)$ and $(P,RQ)$, with $R$ reversing a path. The free masks on the two paths agree in both traversals, so their common mask is palindromic. Each traversal has exactly one unequal antipodal pair because of the initial charge at 0 and the equal chord choices. Hence $P\oplus Q=e_i$ and $P\oplus RQ=e_j$ for singleton words $e_i,e_j$. If $i=j$, $Q$ is palindromic. Otherwise $Q\oplus RQ=e_i\oplus e_j$ shows that reversal exchanges $i,j$, since reversal has at most one fixed point. Then $P$ is palindromic. For a toggle word $z$ on the free mask, take the same $z$ in the second traversal if $Q$ is palindromic and $Rz$ if $P$ is palindromic. In the latter case the two half-words are simultaneously reversed, which preserves the cyclic type. This works in both directions.

The proof uses the actual endpoint charges with **no** concealed double flip. Selecting the private child was what ensured this.

## 5. Counting visited classes

A root word $w\in\{0,1\}^m$ gives $c(i)=w_{i\bmod m}\oplus[i=0]$. Its sole unequal antipodal pair is $\{0,m\}$. For a fixed cyclic type there are at most two images of 0 and two orientations. Once these are chosen, $w_i=c(i+m)$ recovers every bit. There are at least $2^m/4$ root types.

For any root type follow a compatible first pin, the equal second pin and the selected private child if that decision is made. Simplifications and splits on detached satisfiable pieces keep the type. At each signed hit continue in the stored proof using the transport of Section 4. This follows a finite unfolding. Every whole layer after $i$ chords and every intermediate layer after the first pin of chord number $i$ is visited with the chosen type available as a completion. There is no assumption that the proof explicitly constructs all completed words.

Each such representative has $r=m-i$, so at most $2^{m-i}$ types. Each phase at rank $i$ therefore needs at least $2^i/4$ signed classes. Distinct phases and ranks are disjoint by Section 2. Counting the root and both phases for $1\le i\le m$ gives

$$
4T\ \ge\ 1+2\sum_{i=1}^{m}2^i=4\cdot2^m-3.
$$

Since $T$ is integral, $T\ge2^m$. This bound concerns the specified refutation rule with at most one additional private rim decision.

## Verification

* Run `og lean PortSigns.lean --hub pnp --warnings`. The file extends the [pin calculation](https://github.com/goldaj/p-vs-np/blob/9928f12f6eab47c24e3662d4b13a7e45caacbec8/research/opengoat/0a6fb77edaea/PrivatePin.lean) with actual model counts, the protected choice and the implication from signature transport to absence of port flips.
* Run `python check_rim.py` with Python 3.10 or later. [The program](check_rim.py) checks 36,864 candidate signed maps on the ten pins including the two additional pre-subsumption forms. It finds 36 matches, eight with double port flips and none flipping a protected pair. It also recovers the graph, phase and charges from 680 whole and 1,200 intermediate signed residuals with shuffled variable IDs, before and after subsumption and with detached pieces kept or removed.
* The previous [exchange](https://github.com/goldaj/p-vs-np/blob/1e380bfd69299af2743a64c174be61449ad6b50d/research/opengoat/8940c99734ed/Exchange.lean) and [layer count](https://github.com/goldaj/p-vs-np/blob/1e380bfd69299af2743a64c174be61449ad6b50d/research/opengoat/8940c99734ed/AllLayers.lean) files check the word transport and counting implications under their stated hypotheses. The clause reconstruction and application to the proof DAG are in prose above.
