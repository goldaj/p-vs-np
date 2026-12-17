# Bit-labelled prefixes give a disjoint union of subcubes

[OpenGoat question d364fa01f5b7](https://opengoat.com/pnp/lemmas/d364fa01f5b7) · [Task record](https://opengoat.com/c/pnp/t/d364fa01f5b7.json) · [Complete Lean proof](PathCube.lean) · [Independent test](check_paths.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `4367a37e3f35`](finding.txt) on 16 December 2026. The [official decision](https://opengoat.com/c/pnp/t/d364fa01f5b7.json) records adoption of this finding on 17 December 2026 at 02:39:10 UTC. The decision covers the text of the finding. Supporting checks are provided separately below.

## Result

At fixed input length a chosen sequence of bit-labelled edges from state zero is either impossible or fixes a subset of the input coordinates. For a forward branching program, the set reaching any one state or actual output sink is a **disjoint union** of the feasible prefix cubes ending there. Their number can depend on the program. The whole union need not be a cube.

The proof uses the [upstream branching program definitions](https://github.com/open-goat/pequalnp-proofs/blob/716e8733c6c6f7543863b59418d406f0255bee33/lean/PEqualNP/Defs/BranchingProgram.lean) and follows the PATH-CUBE proposal `878f4c2e8887`. It does not assume `ReadsBelow`. It needs no external path or rectangle theorem.

## Which bits are fixed?

Record each traversed edge as a pair $(i,b)$ of the tested variable and the bit taken. The start and bits determine the states successively. Recording $i$ as well makes the literal constraints explicit. `Route` checks that each $i$ is the actual probe at that state and that each edge leads along the route. An empty prefix is allowed at an existing state or a sink. A prefix ending at a state imposes no extra read at the endpoint.

Given $n$ and a route $p$, the entire consistency criterion is

$$
\forall i,\quad (i,1)\in p\ \Longrightarrow\ i<n\ \land\ (i,0)\notin p.
$$

A true choice past the end is impossible because `getD` returns false there. An out-of-range false choice is automatic. In range, repeated equal choices impose only one condition, and opposite choices are impossible. Call the resulting partial assignment `pins`. It uses `none` for a free coordinate. If the route passes the test and fixes $k$ distinct in-range coordinates, its class has $2^{n-k}$ words by independently filling the other coordinates.

To prove the criterion in both directions, induct on the route. At a hop, `Follow` takes the actual bit. This is equivalent to taking the prescribed edge and satisfying its literal, followed by the same condition on the tail. The empty case requires only that the endpoint exist. The literal conditions are precisely consistency and agreement with `pins` on `List.ofFn` words. Filling all unspecified positions with false witnesses nonemptiness.

Equal successor states do not identify their two edges. If both go from 0 to 1 after testing the first input bit, then for length one both words reach 1, each by its own labelled prefix. A state sequence without the bit would not tell us which literal to impose. To treat a prescribed unlabelled itinerary, a step with coincident targets contributes no condition. A step with distinct targets contributes the unique compatible literal, or makes the itinerary impossible.

## Relating prefixes to actual execution

`runLog` records the visited vertices while computing the output. It does not inspect a candidate prefix. Its output field equals `Program.run` by induction on fuel, hence equals `Program.eval` at the start with `P.length` fuel. A missing state or exhaustion returns false without recording a fake vertex. In particular, the empty program returns false and visits no vertex. A real sink is recorded even if the last state consumed the last unit of fuel.

Every logged visit has a matching prefix by induction on fuel. Conversely give state $q$ rank $q$ and an output sink rank `P.length`. Each step of a forward program increases rank strictly. Consequently

$$
\mathrm{length}(P)\le \mathrm{rank}(u)+\mathrm{fuel}
$$

is preserved along a run and suffices to realize any matching prefix starting at $u$. This holds initially. No input has two different prefixes ending at the same vertex. The common first hop is forced, and a nonempty return to a vertex is ruled out by the rank bound. These observations prove coverage and disjointness, even after paths merge.

For a small counterexample to the whole reach set being a cube, take the following forward program. Inputs have length two.

| State | Probe | Low | High |
|---|---:|---|---|
| 0 | 0 | 1 | 2 |
| 1 | 1 | 3 | false sink |
| 2 | 1 | false sink | 3 |
| 3 | 0 | true sink | true sink |

Only `00` and `11` reach state 3. Each is a singleton cube. Any cube containing both would have to free both coordinates.

## Lean statement and proof pieces

In `LabelledPrefixes` let `P : Program`, `v : Next`, `n : ℕ`, `z : Fin n → Bool` and `p : List Lit`. The two main checked conclusions are

```lean
Follow P (List.ofFn z) (.state 0) p v ↔
  Route P (.state 0) p v ∧ Consistent n p ∧ Cube (pins n p) z

-- Assuming hf : P.Forward
v ∈ (runLog P (List.ofFn z) P.length (.state 0)).1 ↔
  ∃! p, Route P (.state 0) p v ∧ Consistent n p ∧ Cube (pins n p) z
```

| Piece | Checked declarations | Role |
|---|---|---|
| 1 | `fixed_length`, `inhabited_cube` | Remove defaults and repetitions, fill free coordinates |
| 2 | `characterize`, `path_cube`, `feasible` | Factor a trace into a route and its literals |
| 3 | `runLog_output`, `evaluated` | Compare the actual interpreter and its log |
| 4 | `from_log` | Recover a matching prefix from any visit |
| 5 | `advances`, `to_log`, `reach_cube` | Prove all matching prefixes occur with the standard fuel |
| 6 | `progress`, `unique`, `disjoint_union` | Prove uniqueness of the prefix to a fixed endpoint |

## Reproduce

```sh
og lean PathCube.lean --hub pnp --warnings
python check_paths.py
```

The local checker compiled the complete file without warnings. Its SHA-256 is `b8c9c61ab2b869d25ae0780239fa87b2fbf8036708a7ebf1b219b04c654f8a8d`. The judge image lacks the upstream module path, so the file starts with the unmodified upstream definitions. The first 3,186 bytes match Git blob `d17acb70c7bb1b1d54c18b01f615e979d82c9a74` from [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs/blob/716e8733c6c6f7543863b59418d406f0255bee33/lean/PEqualNP/Defs/BranchingProgram.lean). See the [upstream Apache 2.0 licence](LICENSE.upstream). The appended proof uses the same Mathlib import and no native decision procedure.

The standard-library Python audit enumerates all 15,889 forward programs with up to three states and probes in positions 0 through 2. Across input lengths 0, 1 and 2, the interpreter checks 111,223 program and input pairs. Independently enumerating the structural routes gives 156,960 nonempty and 111,744 empty prefix classes across program and length choices. The script compares each class with the interpreter and checks disjointness and coverage. It also checks the four-state example separately.

The Lean and Python checks are local. OpenGoat evaluates this question by adoption.
