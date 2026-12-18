# Even cube: sharp loss from an edge touching the central layer

**Analytic follow-up, not Lean-checked or submitted.** In the Boolean lattice on 2r elements, an order-convex gray region containing an edge between ranks r and r+1 has at most binom(2r,r)−r components. Complementation gives the same conclusion for an edge from rank r−1 to r. This is sharp: all rank-r sets together with one rank-(r+1) set. The assertion concerns a central edge, not the mere presence of a noncentral vertex.

Fix x⊂y on the edge. Compress all other-component representatives to central ranks r and r+1 by the same Hall operations as in the [odd case](ODD_CUBE_STRADDLING_COMPONENT.md). Exclude all r+1 rank-r subsets of y and all r rank-(r+1) supersets of x. The remaining graph has a matching that saturates the upper shore; consequently an independent set has size at most the lower shore's size binom(2r,r)−r−1. Adding the fixed component proves the claim.

## Matching proof

Put X=x, i=y\x and W the region outside y, so |X|=r and |W|=r−1. For 1≤j≤r−1, the bin pairs P_j,Q_j are the lower sets without i and their upper pivot mates, with j elements of X and r−j elements of W. Each shore of bin j has size `N_j=binom(r,j) binom(r−1,j−1)`.

Other lower sets L_a contain i with a elements of X and r−1−a of W, for 0≤a≤r−2. Their sizes are `m_a=binom(r,a) binom(r−1,a)`. Other upper sets U_a omit i and have a+1 elements of X and r−a of W, for 1≤a≤r−2. Their sizes are `t_a=binom(r,a+1) binom(r−1,a−1)`. The indicated ranges already account for the excluded neighbors.

For each required upper class U_a, the binomial ratios give `m_a/t_a=(a+1)/a` and `t_a²/(N_a N_{a+1})=a/(a+1)`. Assign demand t_a to bins a and a+1 by capacitated Hall: each demand is at most `(N_a+N_{a+1})/2` and each bin is counted at most twice. For an amount in bin j use both L_a→Q_j and P_j→U_a, spreading weight uniformly over actual edges. All those class pairs are nonempty and regular on each side under permutations within X and W, so the assigned demand does not exceed any L_a vertex's capacity. Fill remaining bin capacity on pivot edges P_j→Q_j. Every upper vertex has incident weight one, and every lower vertex at most one. Hall now gives an integral matching saturating the upper shore.

Independent augmenting-path checks in dimensions 2 through 14 (even) saturated all upper shores, with sizes 0, 2, 12, 52, 205, 786 and 2,996. The proof does not depend on these checks.
