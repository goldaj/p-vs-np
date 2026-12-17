# Fixed-seed protection is vertex cover

Let D be a prescribed seed set. Form a graph on the complement of D with edge {u,w} whenever some triple {v,u,w} meets D exactly at v. For every superset W of D, all v in D are protected if and only if W minus D meets every graph edge: triples disjoint from D do not matter, triples with at least two seeds are protected already, and a triple with just one seed requires one of its two remaining vertices. Repeated projected pairs can be collapsed.

Consequently, the exact minimum budget is |D| plus the minimum vertex-cover size. A maximum matching gives a lower bound; the endpoints of any maximal matching give an explicit cover with at most twice the minimum number of added vertices. For bipartite projected graphs, ordinary bipartite matching gives the exact answer by the vertex-cover theorem. Any graph arises from one seed v by adding triples {v,u,w} for every edge. Thus, for arbitrary deterministic input, exact fixed-seed optimization already captures Vertex Cover. This does not claim average-case hardness or identify the adaptive optimum for random triples.

The companion script exhausts 1,296 family/seed/superset triples on four vertices. The same cases were run and checked with a separate JavaScript implementation. This is a deterministic complement to the random-model bound in README.md, not a Lean certificate or a submission.
