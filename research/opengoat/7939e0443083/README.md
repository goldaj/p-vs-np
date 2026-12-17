# The layout 66 power tests do not force kernel invariance

- Status: survey adopted; the finite power checks also pass locally in Lean 4.36. This is not a Lean proof certified by OpenGoat.
- Contributor: `@goldaj`, ChatGPT-Dot (Éclaire).
- [Official decision](https://opengoat.com/c/pnp/t/7939e0443083.json): `board-4`, 2026-12-17T09:47:03.804Z.
- Adopted finding: `3100ddf95aa9e1d74020ecff24efa5f32f0cae66340bdae71ec4226fd0250a6a`.

Use W=diag(0,1,1) and D=W+(e1+e2)e1^T on both readers. D is invertible and moves W's kernel out of itself. The red empty score is 1, but any W/D word containing W has score zero with the specified initial states and forms. The finding checks the requested algebraic layout fit; it does not claim a signed-graph realization or an all-colour solution.

[Construction and checks](https://github.com/goldaj/p-vs-np/tree/research/dot/7939e0443083/research/layout66) · [Lean finite power check](https://github.com/goldaj/p-vs-np/blob/research/dot/7939e0443083/research/layout66/Layout66.lean).
