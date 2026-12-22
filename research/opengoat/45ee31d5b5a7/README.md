# A two-port refutation with a vertex frontier

[OpenGoat question 45ee31d5b5a7](https://opengoat.com/pnp/lemmas/45ee31d5b5a7) · [Task record](https://opengoat.com/c/pnp/t/45ee31d5b5a7.json) · [Decorated graph](https://opengoat.com/pnp/lemmas/d0471e91ac58) · [Parent rules](https://opengoat.com/pnp/lemmas/b3151f2937d6)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `b4c3aa3a095d`](finding.txt) on 17 December 2026. OpenGoat [adopted this finding](https://opengoat.com/c/pnp/t/45ee31d5b5a7.json) on 2026-12-20 UTC. Process the supplied vertex order while keeping one connected odd component. If $s$ counts the largest suffix frontier, at most $n2^{\max(s-1,0)}$ entries suffice, using identity maps. The supplied cut bound gives $s\le k$.

**Yes.** For a supplied vertex order write $s$ for the largest number of *distinct suffix endpoints* of crossing edges. If the edge cutwidth is $k$, then $s\le k$. On a connected simple cubic graph with $n$ vertices and odd total charge, at most

$$
S=n\,2^{\max(s-1,0)}
$$

whole states need an expansion. The trace has $O(S)$ instructions. A deterministic generator using linear cache scans takes $O(L^8\,4^s)$ bit steps for explicit input length $L$. All hits are literal equality of residuals in original names. On the antipodally chorded cycle a paired order gives $s\le4$ and a linear number of instructions.

The [related full-block audit](https://opengoat.com/pnp/lemmas/9d5b1a848748) considers branching through seven bits per newly touched block. Here only the ports are queried along continuing paths. We also handle eager leaf units, the actual half-pinned blocks, component choices and the parity compression at the boundary.

## 1. State invariant

An edge has opposite ternaries on $145,167,246,257,347,356$ and one positive ternary on $124$. Bits 1 and 2 are the ports. Each vertex forbids the four port triples of wrong parity for its charge.

For a connected remaining graph $H$ and charges $b$, consider the original blocks for its edges and, at each vertex, the clauses forbidding assignments of wrong parity on its remaining ports. Reduce units, proper subsumptions and pure literals. The invariant is that the **actual current component** equals this reduced formula. The description predicts and checks the formula. Every transition in the emitted proof acts on the clauses present.

- Restricting a parity list to a fixed port bit $t$ keeps exactly the forbidden rows with that bit, erases its coordinate and toggles the charge by $t$. This works down to arity zero, where odd charge leaves an empty clause. It also shows why the earlier order of pinning is immaterial.
- In the block, the three perfect matchings of bits 4 through 7 are paired with bits 1, 2 and 3. A two-two split forces contradictory values at the matching of monochromatic pairs. Otherwise each matching has a majority pair and forces the opposite bit. Thus the ports agree in every model. Equal pins $t,t$ extend by setting bit 3 to $t$ and bits 4 through 7 to $1-t$.
- When $|H|\ge3$, every leaf unit sets its own port to the leaf charge. Two leaves cannot share an edge of this connected graph. A single port pin creates no unit and leaves both signs of all six remaining bits. For port 1 set to zero, $+24$ can subsume $+246$ and both signs still survive. Setting it to one satisfies the decoration. Exchanging $(1\,2)(5\,6)$ handles the other endpoint. The remaining block is connected. No clause of width at least two at a vertex can subsume a clause within a single block or conversely.
- Consequently eager simplification leaves precisely the leaf pins, the indicated internal subsumptions and the unchanged remaining data. The nonleaf vertices and blocks form one connected CNF component, including the half-pinned blocks dangling from nonleaves. A leaf already pinned cannot have its charge changed by deleting a different incident edge because it has no such edge.

For a single edge with odd total charge the two leaf units force opposite values, leaving a private contradiction. A single vertex with odd charge already gives the empty clause.

## 2. Legal trace generator

Start in the original connected graph. Maintain an odd component. At a cache boundary choose its least vertex $v$ in the supplied order. Repeatedly process any remaining edge $e=uv$ incident to $v$ while that vertex is still in the chosen component.

1. Read any leaf pins from the actual unit steps. Branch on every other port of $e$, at most two binary branches along a path. Apply unit propagation, subsumption and pure deletion to stability after each pin, closing on an empty clause. A first pin may create a new leaf at its endpoint. Its unit goes into a different block. It cannot change the remote port of $e$. The one-pin check above ensures that a still unqueried remote port occurs with both signs.
2. With unequal pins the remaining five private bits are disconnected from every other clause. They form one inconsistent component. Select it and produce an ordinary binary truth tree on the bits still present, using the same simplifications. Every leaf closes by an empty clause. The port-equality fact only explains why the generator succeeds.
3. With equal pins $t,t$, the private part is satisfiable and separated. In the graph bookkeeping remove $e$ and toggle both endpoint charges by $t$. The total parity stays odd, so some connected component has odd sum. Choose one deterministically and retain its **actual clause component** by a split. If it is the only component no split is needed. The separated private part never has to be projected into another relation or replaced by an equality. Should an odd isolated vertex arise, its empty clause already closes this branch.
4. If $v$ is still present, continue on its remaining edges. When it drops out, the new least vertex is strictly later. Begin a fresh cache lookup there. No chain handles more than three edges at the same vertex.

The local facts establish the invariant inductively. In particular subsumption before the second pin is harmless. For the only extra subsumption, assigning the second port either satisfies both clauses or leaves a unit that subsumes the shortened larger clause. Simplifying a disconnected component cannot change the retained component. Any private work after equal pins is confined to five bits. This also accounts for a component that becomes a single edge while the current vertex is being processed.

The trace uses parity to choose which subproblem to prove. Its only terminal instructions are empty clauses. A shared proof is a reference to an earlier instruction with the identical residual. No parity inference or extension of the proof language is needed.

## 3. Why the number of cache keys is small

At entry with least vertex $v$, the graph is precisely the component of $v$ in the original suffix starting at $v$. Initially this is the input. During one expansion only edges at $v$ are removed. A discarded component has no path back through a surviving edge. Once $v$ drops out, every original edge between remaining suffix vertices survives within the chosen component and no such edge leads out. Skipping over absent vertices leaves the component unchanged. This proves the claim by induction.

For each possible $v$ there is therefore just one graph to consider. Only its vertices touching the removed prefix can have changed charge. If their number is $b>0$, odd total charge fixes the XOR of their $b$ bits, leaving at most $2^{b-1}$ choices. For $b=0$ there is at most one. This proves the stated bound. The implementation uses the whole vector and checks equality of the complete clause sets at a hit.

Cache only at these boundaries and only after constructing the target proof. Within one expansion the depth of port choices is at most six. A private contradiction adds at most five branch levels. Each step changes at most the selected block, the two endpoint constraints and a constant number of newly forced leaf blocks. Hence there are only constantly many reductions and split instructions per expansion, including cache references. This proves the instruction count independently of the cost of locating each component.

## 4. Bit cost and certificate

Use an explicit labelled list of edges, the order and charges. The formula uses consecutive bit names $7e+1,\ldots,7e+7$ for edge number $e$ starting at zero. The same algorithm works with any supplied block and port labelling by retaining those names. Each proof instruction records constant-size tuples of names, literals or subclauses and backward addresses. All addresses have $O(\log S)=O(L)$ bits. No advice or search for signed maps is needed.

For a conservative sequential implementation a residual, the graph bookkeeping and a cache entry each take $O(L^2)$ bits. Repeated scans for units, pure literals, subsumption, connectivity and the next vertex take at most $O(L^6)$ bit steps per call, even with linear symbol lookups. A stack of at most $O(L)$ frames suffices. For each of $O(S)$ calls allow a linear scan of $O(S)$ prior records, comparing entire residuals in canonical clause order. This takes $O(L^6 S^2)\subseteq O(L^8 4^s)$ bit steps including writing the proof. A checker can use the same bound. In the implementation dictionaries accelerate lookups, and equality checks still compare the actual clauses. Equal pins have the explicit private extension above if a trail is desired. The input family always ends in a refutation.

## 5. The antipodal cycle

For $m\ge5$ use the order $0,m,1,m+1,\ldots,m-1,2m-1$. After any nonempty proper prefix of complete pairs only the four ends of the two rim intervals can cross, and no chord crosses. At a first vertex of the next pair there is at most one crossing chord. Its far endpoint is already exposed by a rim edge when there was a preceding complete pair. The new rim edge replaces an exposed endpoint that just left the suffix. At the very first vertex there are only three crossing edges. Thus $k\le5$ and $s\le4$. At most $8n$ whole states suffice.

This order permits early rim branching. The [adaptive lower bound](https://github.com/goldaj/p-vs-np/blob/6d73a4357470a3f4f5c211a63e686bc76faec716/research/opengoat/51800ae46add/README.md) concerns strategies keeping every rim block intact until all chords are set.

## 6. Reproduction

[The trace writer](chord_trace.py) emits a postorder proof with instructions `empty`, `unit`, `pure`, `sub`, `component` and `branch`. The checker `verify` takes only the initial CNF and proof DAG. It restricts literals, checks each simplification or split, checks every child is earlier and compares full residuals on repeated references. The writer uses an explicit stack for graph search. The private truth trees have bounded recursion depth.

Run in this directory with Python 3.10 or later. Choose an unused filename for the trace.

```sh
python chord_trace.py --ladder 5 --write ladder5.json
python chord_trace.py --ladder 5 --verify ladder5.json
python test_traces.py
og lean ChargeFrontier.lean --hub pnp --warnings
```

For other graphs use `--input graph.json` instead of `--ladder 5`. For example, the following describes a charged complete graph on four vertices.

```json
{"order":[0,1,2,3],"ones":[0],"edges":[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]}
```

[The tests](test_traces.py) exercise 116 additional ordered and charged instances on the complete graph, the complete bipartite graph with two sides of size three, and two subdivided complete graphs joined by a bridge. Four intentionally corrupted proofs are rejected. The following trace counts include deterministic simplifications and private closures.

| $m$ | Order | $k$ | $s$ | Cached states | Instructions | Shared references |
|---:|:---|---:|---:|---:|---:|---:|
| 5 | paired | 5 | 4 | 51 | 3,317 | 30 |
| 6 | paired | 5 | 4 | 67 | 4,225 | 38 |
| 7 | paired | 5 | 4 | 83 | 5,133 | 46 |
| 8 | paired | 5 | 4 | 99 | 6,041 | 54 |
| 10 | paired | 5 | 4 | 131 | 7,857 | 70 |
| 12 | paired | 5 | 4 | 163 | 9,673 | 86 |
| 5 | rim order | 7 | 6 | 91 | 6,517 | 62 |
| 6 | rim order | 8 | 7 | 187 | 13,221 | 126 |

[ChargeFrontier.lean](ChargeFrontier.lean) proves exact restriction of forbidden patterns, deletion parity and the finite bound for boundary vectors of prescribed parity. The local standalone check passed without warnings. The graph invariant and bit-cost argument are given above. The OpenGoat question is evaluated by adoption.
