# Global tight counts with and without a spare occurrence

For width-exactly-three clauses on distinct variables with degree cap five and sole all-zero model:

- **10 clauses** are possible with six variables, but every degree is saturated. The new [six-variable witness](PinsSixSaturated.lean) checks exact width, all 64 inputs, ten clauses, and degrees [5,5,5,5,5,5] in Lean 4.36.0 (SHA-256 4a1578e3e530b95642e424e4460224033d74e0382ea7fe69d52b45d7f0209134).
- **11 clauses** are necessary and sufficient if at least one variable must have a spare occurrence below five. The existing [seven-variable witness](PinsAtMostFive.lean) actually has two spare occurrences on its pin. The exclusions below use elementary arguments and finite exact code, not formal verification of the lower bound.

## Why eight variables cannot use ten clauses

Choose one mandatory singleton cube per variable. The eight distinct chosen cubes cannot forbid the all-ones input or any input with only one zero. The two remaining cubes must both have all three bits set to one: otherwise one all-positive cube would need three distinct sole-zero inputs covered by only one other cube. Their supports A,B must be disjoint, or the input with sole zero at a common vertex survives. Relabel irrevocably to A={0,1,2}, B={3,4,5}. The singleton choices give an eight-vertex graph of outdegree two. For a support to avoid those cubes, each vertex must have an out-neighbor still in it; any such nonempty support contains a directed cycle. After the two all-positive cubes, a satisfying nonzero support exists precisely when at least one of the nine induced graphs deleting one vertex in A and one vertex in B still has a directed cycle. In one direction choose a vertex omitted in each triple. In the other the vertex set of the remaining cycle survives all ten cubes.

[The verifier](no-ten-eight.c) enumerates outgoing neighbor pairs by vertex, respecting indegree ≤3 on A∪B and ≤4 on the other two vertices. It keeps reachability for the nine six-vertex induced graphs, pruning a partial graph only when insertion closes a directed cycle in any one of them. A cycle once present cannot disappear by adding edges. It processes **6,638,514 partial assignments** and rejects **106,538,529 cycle-making choices**, with no complete graph left. An independent replay updating each closure from scratch with Warshall's loop gave the same counts. Compile with `cc -O3 no-ten-eight.c -o /tmp/no-ten-eight` and run the executable.

## Global conclusion

With nine or more variables and at most ten clauses, the necessary singleton cubes leave at most one extra, whereas at least two are required for the top layers. At eight variables, the exact graph search above excludes ten. At seven variables, the [earlier exact two-part search](TEN_CLAUSE_EXCLUSION.md) excluded ten, including a replay with digon pruning turned off (9,985,515 graphs in the two-positive case). At six variables, ten clauses consume all thirty degree slots, and the witness attains it. The prior analytic exclusion of nine, the eight-clause divisibility argument, and the degree-cap volume checks below six variables exclude smaller options.

These are results on one exact class of gadgets, not a proof of P vs NP or an OpenGoat verdict. The MILP that suggested the six-variable witness needs no trust: the disclosed table is checked exactly in Lean. No Lean certificate is claimed for the exhaustive exclusions.
