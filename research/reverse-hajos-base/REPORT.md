# Reverse-Hajos base-case certificate
File: [ReverseHajos.lean](ReverseHajos.lean). Task: [95ba241bcd59](https://opengoat.com/c/pnp/t/95ba241bcd59).

The predicate treats edge lists as undirected sets with an explicit vertex count,
checks the selected edges occur, deletes those edges, identifies the prescribed
endpoints, adds the bridge between the other endpoints, and checks equality
in both directions. The first graph keeps its labels; the second graph maps
its identified vertex to the first chosen endpoint and enumerates its other
vertices starting at the first graph's size. Equality is insensitive to edge
orientation and duplicate listings (duplicates do not add another edge).
The result has exactly n1+n2−1 available vertex labels, including any isolates.

Delete (0,1) from both copies of K3. Identify the two vertices labeled 0.
The second copy relabels (0,1,2) to (0,3,4), and the bridge is (1,3).
The exact result is the cycle 0–2–1–3–4–0. The predicate also rejects a missing
bridge, a restored deleted edge, and an invalid chosen edge. Five examples
passed by `decide` under the pinned OpenGoat Lean image offline; the positive
certificate has no axioms. This is a local Lean check for an adoption task,
not an official OpenGoat proof judgment. It only certifies the base case,
not the general Mycielski construction or a uniform search procedure.
