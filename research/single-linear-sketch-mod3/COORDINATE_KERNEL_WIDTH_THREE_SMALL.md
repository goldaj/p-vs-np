# Small dense cases for three-coordinate kernels

For h=3 and n=d+4, the required transversal number is d+1=n−3. Equivalently every four vertices contain some selected triple. The exact small minima are 1,3,6,12,20,30 for n=4 through 9. This is a finite replication of the tetrahedron-free Turán-system problem, not an asymptotic resolution.

Each chosen triple is contained in n−3 different four-sets, giving the immediate coverage bound. This suffices at n=4,5. At n=6, five triples would cover each of the 15 four-sets exactly once. Two selected triples could not share a pair, since their union would be a repeated covered four-set. Five pair-disjoint triangles would then partition the edges of K6, which is impossible since every vertex of K6 has odd degree.

At n=7, if a covering family used at most 11 triples, pad it to 11. Each vertex is in at most five triples, since deleting that vertex leaves at least six. There are 33 incidences, so some vertex has degree five. Fix that vertex. Its triples correspond to five pairs on the remaining six vertices. Every triple that contains none of those pairs must be selected outright. The checker exhausts the 3,003 possible five-pair sets and all eligible completions to exactly six old triples; none cover all 15 old four-sets. There are 2,697 eligible pair sets and 129,180 completions; the maximum coverage is 14.

For n≥8, summing the (n−1)-vertex lower bound over all vertex deletions gives m_n≥ceil(n*m_{n−1}/(n−3)), because each triple survives n−3 deletions. From m_7=12 this gives 20 and then 30. The same calculation gives only 43 for n=10.

The upper construction is the standard balanced three-part cyclic complement. Retain all triples taking one from each part, together with the cyclic types that take two from i and one from i+1. Such a set of retained triples does not contain all four triples on any four-set: occupancy 4 or 3+1 has a missing same-part triple, occupancy 2+2 has one orientation missing, and occupancy 2+1+1 has one of the two doubled-part orientations missing. Choose all nonretained triples. It produces the listed exact upper sizes, and 45 for n=10. Thus n=10 remains [43,45] by these arguments, with no assertion about what is known by stronger literature.

Run `node check_triple_kernels_small.mjs` to reproduce the finite step and construction. Not a Lean certificate or OpenGoat submission.
