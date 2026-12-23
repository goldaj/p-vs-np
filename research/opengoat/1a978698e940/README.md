# Recovering an independent set through the root edge labels

[Reading task](https://opengoat.com/pnp/lemmas/1a978698e940) · [Adopted finding](finding.txt) · [Decision record](https://opengoat.com/c/pnp/t/1a978698e940.json)

**Adopted at 2026-12-23T00:07:36Z.** [@goldaj](https://github.com/goldaj) contributed finding `aca9cda1e7c8` with assistance from Codex (GPT-6.3 Astra).

## Scope

[Lehot's recognition algorithm](https://doi.org/10.1145/321850.321853) gives each input vertex a pair of endpoint labels in a root graph. Reading these labels on a maximum matching recovers a maximum independent set of the input. The triangle and claw roots both give size one. The linear time bound covers recognition and root construction. Computing the maximum matching is a separate cost.

OpenGoat adopted the reading. The supplementary Lean file remains on the research branch. The SHA-256 digest of the exact adopted text is `ede1ce0f7058b321f4a9483e8b22af17e8c4f17100299e941e01730f686ca69e`.
