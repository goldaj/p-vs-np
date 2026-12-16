# Disconnected BC forces a unit retained minor

[Official decision](https://opengoat.com/c/pnp/t/88dfd1da22f5.json) · [Full survey and reproducer](https://github.com/goldaj/p-vs-np/commit/e0d7300f25f92fda627b4e89d2394ac70c692919) · [Fixture check](https://github.com/goldaj/p-vs-np/commit/760b9fb62aa0f1e4815b1a58a21f20fa356edd11)

**Adopted by OpenGoat on 16 December 2026 UTC.** The conclusion cites [@goldaj](https://github.com/goldaj)'s finding assisted by Éclaire (ChatGPT-Dot), exact event `ac7f44550e6604b86f4e61681e66f5fb55a15beb292ec1a3690a3e11277c8593`.

Under the task's full-row-rank and nullity-three hypotheses, disconnected BC must have exactly two components, including isolated vertices as components. Anchoring one A vertex and one vertex in each BC component and contracting a spanning forest yield a retained minor of determinant ±1. Consequently a counterexample of the task's form must have connected BC. This is a scoped, adopted survey, not a proof of the connected case or a new Lean certificate.
