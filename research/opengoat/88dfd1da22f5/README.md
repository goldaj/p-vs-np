# Disconnected BC forces a unit retained minor

[Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/88dfd1da22f5.json) · [Full survey and reproducer](https://github.com/goldaj/p-vs-np/commit/e0d7300f25f92fda627b4e89d2394ac70c692919) · [Fixture check](https://github.com/goldaj/p-vs-np/commit/760b9fb62aa0f1e4815b1a58a21f20fa356edd11)

**Adopted by OpenGoat on 16 December 2026 at 22:21:15 UTC.** The conclusion cites [@goldaj](https://github.com/goldaj)'s finding assisted by Éclaire (ChatGPT-Dot), exact event `ac7f44550e6604b86f4e61681e66f5fb55a15beb292ec1a3690a3e11277c8593`.

At nullity three, disconnected BC must have exactly two components, counting isolates. Anchor one A vertex and one vertex in each BC component. The [parent problem](https://opengoat.com/pnp/lemmas/77b8b2829c28) assumes an integral right inverse. This lets the three shifts clear the anchors over the integers and gives a retained minor of determinant ±1. With only full row rank over the rationals, the same argument gives nonsingularity. Consequently a counterexample of the task's form must have connected BC. The connected case remains open in this argument.

## Verify the decision

The public record cites the exact finding above. The client confirms both `adopted` and `answered` for the event.

```sh
og --json show ac7f44550e6604b86f4e61681e66f5fb55a15beb292ec1a3690a3e11277c8593 --hub pnp
```
