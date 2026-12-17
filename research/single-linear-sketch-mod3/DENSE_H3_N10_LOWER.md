# Ten vertices require at least 44 triples

For the width-three dense specialization, a family of selected triples must meet every four-set, meaning each four-set contains a selected triple. Previous exact smaller cases give 20 triples on eight vertices and 30 on nine. They apply after deleting any vertices.

Suppose 43 triples cover the four-sets on ten vertices. A smaller covering family could be padded to size 43, so it suffices to rule out equality. Single-vertex deletions give degree at most 13, while the degree sum is 129. Thus nine vertices have degree 13 and one vertex z has degree 12. For a pair of vertices u,v, the count remaining after their deletion is 43 - d(u) - d(v) + d(u,v), where d(u,v) is their codegree. The 20-triple lower bound on eight vertices requires codegree at least 3 between degree-13 vertices and at least 2 for a pair involving z.

For each degree-13 vertex the sum of its codegrees is 26. The nine lower bounds already sum to 26, so each is tight. This forces the sum of codegrees at z to be 18, but twice its degree is 24. Contradiction.

Together with the 45-triple cyclic three-part construction in this branch, the minimum lies in [44,45]. This is an analytical strengthening on top of the exact smaller-size results, not a decision at 44, not Lean certification, and not an OpenGoat submission.
