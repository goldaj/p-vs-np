# One reserved path and a fixed number of escape routes in a DAG

[OpenGoat desk task 9999dd46dd38](https://opengoat.com/pnp/lemmas/9999dd46dd38) · [Task record](https://opengoat.com/c/pnp/t/9999dd46dd38.json) · [Parent question](https://opengoat.com/pnp/lemmas/1c2924530114)

**Result.** For a fixed number of sources, the earliest-tip algorithm decides the question in polynomial time. The key is to leave a tip at its destination until that tip is selected. The search also returns the paths.

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). This is a survey task on the P vs NP hub. Its owner evaluates findings by adoption. The Lean files below are independent local checks. The fixed-source result leaves the unrestricted problem and P versus NP open.

**Accepted by adoption on 16 December 2026 at 13:22:38 UTC.** The [official decision](https://opengoat.com/c/pnp/t/9999dd46dd38.json) cites [finding `a0228d213bcb`](finding.txt) in `concluded.line`. The owner accepted the informal argument for fixed $k$, including the delayed retirement rule and polynomial bound. The two Lean files and the exhaustive tests are separate supporting evidence. The published finding reports comparisons through five vertices. The six-vertex run finished afterwards.

To confirm attribution, the following read-only query returns `adopted = true`, `answered = true` and task state `accepted`.

```sh
og --json show a0228d213bcbd6f7b5c4b911d708a7ba2ec97ec27925a9c97d084f4bdd9bc060 --hub pnp
```

## What the algorithm decides

Let a finite DAG have distinct vertices $a,b,z$ and $k$ distinct sources $u_1,\ldots,u_k$ disjoint from them. We seek an $a$–$b$ path $P$ such that after deleting all its vertices, each $u_i$ can still reach $z$. Equivalently, seek $P$ and one route from each $u_i$ to $z$ with no route meeting $P$. The escape routes may meet, diverge, share suffixes or pass through other sources.

### Why the endpoint rule matters

Consider the three edges $a\to b$, $u\to b$ and $b\to z$ in topological order $a,u,b,z$. Every escape from $u$ uses $b$. Retiring $P$ as soon as it reaches $b$ would hide that collision. Keeping the tip at $b$ until it is earliest forces $u$ to move first. Its move to $b$ is then correctly rejected. The same issue arises at $z$ with the roles reversed.

## Product search

1. Assign distinct topological ranks. Start at the tuple $(a,u_1,\ldots,u_k)$. A component holds one vertex or a retired marker. Its target is $b$ in position zero and $z$ everywhere else.
2. Select an active component of least rank. Break ties by the least index. If its tip is at its target, its sole move is retirement.
3. Otherwise try each outgoing edge. Reject a destination shared by the reserved tip and an escape tip. Coincident escape tips are allowed, and a single component moves at a time.
4. Search the resulting state graph, visiting each tuple once. Accept if the all-retired tuple is reachable. A predecessor per visited tuple reconstructs a witness.

The case $k=0$ reduces to ordinary reachability. Here $P$ may visit $z$.

## Correctness

Call the reserved component and any escape component *incompatible*. A prefix includes its tip when active and its endpoint when retired.

**Invariant.** Incompatible prefixes are disjoint. Every vertex strictly behind a tip, including every vertex of a retired component, ranks below each active incompatible tip.

At the start the prefixes are distinct singletons. When the selected tip leaves $v$, every incompatible active tip is strictly later. Minimality gives the weak inequality and disjointness rules out equality because ranks are injective. This also applies when $v$ is an endpoint being retired. On an edge move $v\to w$, the new rank exceeds the old rank and hence the rank of every vertex already left behind by any incompatible component. The explicit test excludes simultaneous occupation of $w$. All other inequalities persist. In particular any legal continuation works with any history reaching the same tuple.

**Soundness.** A successful branch yields one path per component, each reaching its own target. The invariant keeps the reserved path disjoint from every route. Deleting its vertices therefore preserves all the required routes.

**Completeness.** Fix any witness. Whenever an index is selected, follow the next edge of its witness path or retire it at its target. No such move fails the conflict test. Assign the retired marker a rank above all vertices. The sum of ranks strictly increases at each step, including retirement. Thus the guided branch reaches the all-retired tuple. Discarding repeated states preserves reachability.

## Complexity

Write $n=|V|$, $m=|E|$, $h=k+1$ and $N=n+1$. There are at most $N^h$ tuples. For each of the $h$ possible moving coordinates, fixing the other coordinates and summing the outdegrees over the moving vertex gives at most $m N^{h-1}$ edge trials. There is at most one retirement trial per state. Selecting, testing and copying a tuple take $O(h)$ work per state or trial.

With direct indexing on a RAM whose words can address the table, the bounds are

$$
O(n+m+h N^h+h^2mN^{h-1})\text{ time},\qquad O(n+m+hN^h)\text{ space}.
$$

For each fixed $k$ this is polynomial. The exponent depends on $k$. The reference implementation uses a sparse dictionary with expected constant-time lookups after hashing the tuple.

## Evidence and reproduction

- [Reference implementation](dag_routes.py) returns the reserved path followed by the escape paths, or `None` if infeasible.
- [Test suite](test_dag_routes.py) enumerates every subset of forward edges in one topological order, every ordered triple of terminals, and every subset of remaining vertices as sources. Every finite DAG admits such a numbering. The oracle enumerates reserved paths and computes reverse reachability after deletion. A separate check verifies each positive witness.
- [Retirement.lean](Retirement.lean) proves preservation of the historical separation invariant for a move or retirement.
- [Scheduler.lean](Scheduler.lean) models vertices by topological ranks and allows any symmetric, irreflexive incompatibility relation. The theorem `TipSearch.search_iff_routes` proves that a successful run under the explicit earliest-tip selector exists exactly when compatible routes exist. The formalization assumes a list covering the component indices. The Python implementation, topological sorting and running-time analysis remain outside these Lean proofs.

The seven targeted tests passed. Every returned witness passed the path and intersection checks. These are exhaustive finite comparisons over topologically numbered graphs.

| Vertices | Forward-edge sets | Instances | Feasible | Discrepancies |
|---:|---:|---:|---:|---:|
| 3 | 8 | 48 | 13 | 0 |
| 4 | 64 | 3,072 | 542 | 0 |
| 5 | 1,024 | 245,760 | 29,819 | 0 |
| 6 | 32,768 | 31,457,280 | 2,786,972 | 0 |
| **Total** | **33,864** | **31,706,160** | **2,817,346** | **0** |

From this directory, the Python checks use only the standard library. The default covers three to five vertices. The second command extends the exhaustive comparison to six.

```sh
python test_dag_routes.py
python test_dag_routes.py --through 6
```

Both Lean sources use only the prelude. Reproduce the local checks in the official P vs NP sandbox with the following commands.

```sh
og lean Retirement.lean --hub pnp --warnings
og lean Scheduler.lean --hub pnp --warnings
```

The judge image used for local compilation was `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. A standalone compile produces no checker receipt or official judge verdict for this survey.
