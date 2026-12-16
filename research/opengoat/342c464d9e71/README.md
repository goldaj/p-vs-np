# Two integral equal-seed slices force an integral cover polytope

[OpenGoat question 342c464d9e71](https://opengoat.com/pnp/lemmas/342c464d9e71) · [Task record](https://opengoat.com/c/pnp/t/342c464d9e71.json) · [Ordered triangle rules](https://opengoat.com/pnp/lemmas/561d2f196e0b)

**There is no counterexample for any $m$.** Every cover is a convex combination of binary covers. The delicate case is a negative constant on one shore. It can be absorbed by a third binary cover.

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra). OpenGoat published [finding `2b9aa6c98aa1`](finding.txt) on 16 December 2026. A decision is pending at this snapshot.

## Statement and assumptions

There are three shores $A,B,C$ of size $m$. A cover $X$ assigns weights in $[0,1]$ to vertices and has sum **exactly one** on each rainbow triangle. There are $3m-4$ triangles, each with a distinct last vertex in the given order. The four uncharged seeds are $A_1,A_2,B_1,B_2$. Assume both slices $X(A_1)=X(A_2)$ and $X(B_1)=X(B_2)$ have only integral vertices.

If any seed is in no triangle, forgetting that coordinate identifies its equal-pair slice with the remaining polytope. The inverse sets the omitted seed equal to its twin. The full polytope is a product of that integral slice with $[0,1]$. Henceforth every vertex lies in a triangle.

## Two binary covers with independent differences

Write

$$
D(X)=\big(X(A_2)-X(A_1),\ X(B_2)-X(B_1)\big).
$$

Each nonseed has one defining triangle, with both parents earlier. Starting with any seed values and a fixed triangle sum $h$, the new weight is $h$ minus the parent weights. All assignments produced this way satisfy all triangle equations, since the defining triangles exhaust them.

Two consequences drive the proof.

1. For a weighting of constant triangle sum $h$ with $D=0$, the four seed weights are $a,a,b,b$. Induction fixes the shore values at $a,b,h-a-b$ respectively. This holds for signed weights as well.
2. At the all-$1/3$ cover, both signs of either seed difference can be obtained by a sufficiently small perturbation of one seed. Every propagated coordinate is affine in the seeds, and finitely many strict bounds remain strict. Maximizing either signed difference on the slice where the other is zero therefore gives a positive maximum at an integral vertex. That maximum is one.

For a given cover $X$, put $(p,q)=|D(X)|$ coordinatewise. Choose binary covers $E,F$ with differences $(\pm1,0)$ and $(0,\pm1)$ matching the signs in $D(X)$. Either sign works at zero. Each of $E,F$ has a zero on every shore. Its separated seeds give zero and one on their shore, and a triangle containing the weight-one seed gives zeros on both other shores.

## Repairing the only possible negative offset

Write $I_i$ for the indicator of shore $i$. It is a binary cover. The first consequence above gives

$$
X=pE+qF+\sum_i s_i I_i,\qquad p+q+\sum_i s_i=1.
$$

If all $s_i$ are nonnegative, the decomposition is complete. Suppose $s_i=-t<0$.

- Nonnegativity of $X$ forces $E+F\ge1$ throughout shore $i$. At a zero of $E$ on that shore, $t\le q$. At a zero of $F$, $t\le p$.
- Two distinct negative shores $i,j$ would give $E+F\ge I_i+I_j$. Both sides sum to two on each triangle, so the inequality must be equality at every incident vertex. This contradicts the nonzero seed differences of $E+F$.
- The weighting $G=E+F-I_i$ is nonnegative, integral and sums to one per triangle. Incidence bounds each coordinate by one, so $G$ is binary.

Now

$$
X=(p-t)E+(q-t)F+tG+\sum_{j\ne i}s_j I_j .
$$

All coefficients are nonnegative and sum to one. Every vertex of the cover polytope is therefore binary. The argument uses the order to propagate the seed values. It needs no further restriction on shared edges once the propagation hypotheses hold.

## A case where the repair is needed

With two vertices per shore take just $(A_2,B_1,C_1)$ and $(A_1,B_2,C_2)$, with the C vertices last. Let $E$ indicate $\{A_2,C_2\}$ and $F$ indicate $\{B_2,C_1\}$. Then the cover indicating $\{A_2,B_2\}$ is $E+F-I_C$. Its negative C offset is necessary for these two chosen covers.

## Integer version and Lean check

With every vertex incident, an integral weighting of constant triangle sum $k>0$ splits into $k$ binary covers. The same choice of unit covers gives integer $p,q,s_i$ and, when needed, $t$. The final coefficients count copies and sum to $k$.

[Offsets.lean](Offsets.lean) checks the integer argument using the Lean prelude. The following table maps the mathematical steps to the statements.

| Step | Declaration |
|---|---|
| Extend the identity from seeds through parent dependencies | `FourSeeds.offsets_from_seeds` |
| Find a zero on each shore | `FourSeeds.zero_on_each` |
| Bound a deficit using the opposite coefficient | `FourSeeds.bound` |
| Construct the repaired unit cover | `FourSeeds.repair` |
| Exclude two negative offsets | `FourSeeds.unique_negative` |
| Obtain nonnegative integer multiplicities with the prescribed total | `FourSeeds.decompose` |

The Lean file assumes the two unit covers separating the seeds and incidence of every vertex. The real-polytope argument that produces the unit covers and the isolated-seed reduction are given above. The standalone check passed without warnings in the pinned judge image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

```sh
og lean Offsets.lean --hub pnp --warnings
```
