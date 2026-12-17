# Exact uniform-alphabet cut transfer and a restricted averaging bound

Let X have rank at most r at cut J, and fix cut K. All position alphabets have the same size n. Write a,b,c,d for the product dimensions of the four blocks J∩K, J minus K, K minus J, and the complement of both, respectively. Across K the separated products become Kronecker products of an a×b matrix and a c×d matrix. The exact largest possible rank across K is

`min(ac,bd, r min(a,b) min(c,d))`.

For r=0 this is immediate. Otherwise if the matrix factors have the same rectangular orientation, or one is square, one rank-one product reaches the smaller target dimension. In the crossed case, after taking transposes or swapping factors, take b>a and c>d. Both b/a and c/d are integer powers of n; n=1 is immediate. For i=1,…,s, where s=min(r,b/a,c/d), use an A_i extracting the ith disjoint a-column block, and a B_i injecting the d input coordinates into the ith disjoint d-row block. The i-th Kronecker product maps a private ad-dimensional input block to a private ad-dimensional output block, with identity on the corresponding coordinates. The sum has rank s ad, matching the cap. This works over every field.

More generally, one integral crossed ratio suffices even for arbitrary dimensions. If b/a is integral, take s=min(r,b/a) disjoint input blocks on the A side and choose the B images to span dimension min(c,sd). Outputs together have dimension a min(c,sd), matching the cap. This explains why the rank-two defect in the anisotropic example does not invalidate sharpness for the uniform task.

## A bounded use of averaging

Choose a random cut K by assigning one independent fair endpoint of each of the k copied pairs to its row side. The doubled-word rank is n^k for every such K. For a rank-one term with cut J_i, let s_i be the number of copied pairs split by J_i. If R_i is binomial with parameters (s_i,1/2), the two oriented distances are k±(s_i−2R_i). The exact rank-one bound, using the better orientation, is n^k n^(−|s_i−2R_i|). Subadditivity and expectation imply

`1 <= sum_i E[n^(−|s_i−2R_i|)]`.

For n≥2 each expectation is at most three times the largest atom of the corresponding binomial (bound by the sum of n^(−|j|) over all integer j). Thus if every cut splits at least s≥1 copied pairs, m=Ω(sqrt(s)) by the central-binomial estimate. For an antipodal copied-word pairing, any nonwrapping contiguous interval of length at most k splits exactly its length. Cuts with s_i=0 contribute a unit by this estimate, so this is not a general unrestricted-circuit lower bound. Exact transfer is an extremum for one tensor and one target cut, not a simultaneous rank-realizability assertion.

This companion was not separately submitted to OpenGoat or checked in Lean. See PRIOR_WORK.md for the related bridge-graph literature.
