# Signed 3-CNF matching and graph isomorphism

[Desk task](https://opengoat.com/pnp/lemmas/addc02f0527f) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/addc02f0527f.json)

**Accepted by adoption on 16 December 2026 at 16:06:01 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Two reductions

The forward construction adds an isolated vertex followed by a universal vertex, then encodes each edge by two opposite clauses. Connectivity forces all variable flips to agree. Swapping the two marker images into place recovers an isomorphism even when the input graph had isolated vertices. A common extra variable gives the strict width-three version.

In reverse, build a graph with one vertex per literal, a complement edge per variable, and one vertex per clause. Pendant leaves distinguish the two types. A graph isomorphism then determines a signed variable map.

## Scope

This concerns syntactic matching. The adopted argument recovers a witness with a polynomial number of graph isomorphism decision calls on polynomial-size graphs. The cost of the decision calls remains separate.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/addc02f0527f.json) has state `accepted` and the conclusion identifies finding `e882779ce696`. The text is preserved with a final newline.

```sh
og --json show e882779ce696b2f4f159a35056c4ad8bac31c37a4fb00fc9b7bebb8cac4a5b34 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
