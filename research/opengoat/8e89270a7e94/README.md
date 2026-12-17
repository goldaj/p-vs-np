# Signed singleton probes on one-leaf graphs

Independent study for [OpenGoat question 8e89270a7e94](https://opengoat.com/c/pnp/t/8e89270a7e94). This addresses the question and the public proposal's signed-distance model, extending its order-five case. It is not a Lean certificate or a submission.

Consider a simple graph with n vertices and n edges, positive degrees and unique leaf z. Let h be the unique degree-three vertex; the degree sum forces every other vertex to have degree two. Necessarily n ≥ 4. Probes consist of all graph edges and the singleton rows except those deleted in U. A vertex label evaluates as its incidence bit, the null label as zero, and a sign adds an XOR bit. A deficient witness has distance at most one, identified up to swapping labels or negating both signs.

The full classification is:

* Every order: U={z}, with the null/leaf pair and relative sign 0.
* Order four: write a,b for the other two vertices. Also U={h,a} with pair {z,b}, and U={h,b} with pair {z,a}, both relative sign 1.
* Order five: also U=N(h) minus {z}, with pair {h,x}, where x is h's unique nonneighbor distinct from h, and relative sign 1.
* Order six and up: no more minimal masks. In particular disconnected cases do not introduce duplicates.

For relative sign 0, the edge distance delta is deg(v) for null/v and deg(u)+deg(v)−2[uv is an edge] for distinct vertices. Singleton rows add one for every surviving label vertex. The only possible deficient null pair is null/z, requiring deletion of z. The only possible deficient distinct-vertex pairs have z and an adjacent degree-two vertex (and require both deletions). Their masks strictly contain {z}. Equal labels at opposite signs differ on all edge probes.

For relative sign 1 and distinct labels the edge distance is n−delta. Among singleton rows, exactly the surviving vertices outside the label set disagree. If the edge distance is one, all vertices outside the label set must be deleted. If the edge distance is zero, all but at most one must be deleted. Thus n≥7 is impossible because delta≤5. At n=6, only a nonadjacent degree-three / degree-two pair can qualify (delta=5), but the required deletion includes z. At n=5, the only way to avoid deleting z is either to use z as a label (the unique nonadjacent h/z case, delta=4) or to leave z as the one survivor outside a pair (h and a degree-two nonneighbor x, delta=5). Both give exactly N(h) minus {z}, with the same stated rule for x. At n=4 the graph is a triangle plus a leaf; no edge distance zero is possible, and among pairs containing z only its two nonadjacent degree-two vertices have edge distance one. These give the two recorded complements. The formulas also give uniqueness of the witness at each listed mask: at {z}, no opposite-sign pair can have so few singleton deletions; each exceptional mask excludes z and its qualifying opposite-sign pair is unique by the cases above.

`node check.js` regenerates every labelled graph for orders 4–6 (12, 120, and 1,080 respectively) and checks all deletion masks and witness fibers. The degree argument, not enumeration, covers higher orders and does not assume connectedness.
