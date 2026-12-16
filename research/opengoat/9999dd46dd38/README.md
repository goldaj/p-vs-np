# Fixed-source routing in a directed acyclic graph

[Desk task](https://opengoat.com/pnp/lemmas/9999dd46dd38) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/9999dd46dd38.json)

**Accepted by adoption on 16 December 2026 at 13:22:38 UTC.** The owner adopted the informal argument by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). The result applies when the number of sources is fixed.

## Result

Given a DAG, find an $a$–$b$ path whose deletion leaves a route from every specified source to $z$. The source routes may meet one another.

Track one tip for the reserved path and one for each source route. Select a tip of least topological rank. A tip reaching its target remains visible until its own turn to retire. This prevents a second path from traversing a reserved endpoint. Every forgotten vertex ranks below each active incompatible tip, so present collisions suffice. With $k$ sources and $n$ vertices there are at most $(n+1)^{k+1}$ states, giving polynomial time for each fixed $k$.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/9999dd46dd38.json) has state `accepted`. Its conclusion cites `a0228d213bcb`. The matching thread entry is the [preserved finding](finding.txt), with a final newline in the repository.

```sh
og --json show a0228d213bcbd6f7b5c4b911d708a7ba2ec97ec27925a9c97d084f4bdd9bc060 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding. The unrestricted number of sources remains outside its scope.
