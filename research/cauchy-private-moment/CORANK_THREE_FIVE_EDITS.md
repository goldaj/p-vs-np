# Five edits are necessary and attainable for corank three

**Scope:** over rational poles, for every n>=5 the minimum over legal n by n Cauchy matrices of the number of entries to change to reach rank <=n−3 is **five**. The lower bound is pointwise in the poles, and the upper bound is existential. This is not a generic-pole result or a fully formalized Lean theorem, and no research-priority claim is made. It is an independent supplement, not an OpenGoat submission or a recharacterization of the earlier private-prime study.

## Lower bound and support restriction

Let A be Cauchy, V=A^−1, and F an edit matrix. Cauchy matrices are totally nonsingular, and V is also totally nonsingular by complementary minors (the inverse formula below gives another proof). If F is supported on q rows, write F=UE where U is the column selector for those rows and E contains their edited entries. The kernel of A+UE is isomorphic to that of I_q+EVU: take a kernel vector x to E x and recover x=−VU(E x). Thus q<=2 cannot give corank 3. If q=3 and there are at most five edits, some edited row is a singleton. Corank 3 would require I_3+EVU=0, but that singleton contributes a nonzero inverse entry at every off-diagonal position in its row. The same applies after transposing.

For four or fewer edits, the remaining case necessarily consists of four edits in a matching: distinct rows and columns. Writing F=U D W^T with diagonal invertible D on those edges, the compressed kernel matrix is D^−1+W^T VU of size four. It has a fully off-diagonal 2-by-2 inverse submatrix, taking two distinct indices for the rows and the other two for the columns. That minor is nonzero, while nullity 3 requires rank at most one. Impossible.

In fact, if **exactly five** edits succeed, their support is a matching. If either shore has exactly four touched vertices, orient it as the edited rows; the other shore has at least four. Three of the rows are singletons and two of them must edit distinct columns (otherwise a common singleton column plus the double row would give at most three edited columns). In I_4+EVU these two singleton rows, restricted to the two complementary column indices, again give a nonzero scaled 2-by-2 minor. This excludes every nonmatching support, including the transposed case.

## Exact rational witness and all dimensions

Let i,j range from 1 to 5 and V_ij=i/(36−ij)=1/(36/i−j). Define δ as
`[-162/202895, 81/123760, -4/3465, 81/17920, -1620/31031]`.
The diagonal of N=V+diag(δ) is
`[161/5797, 977/15470, 127/1155, 733/3584, 1135/2821]`.
Exact rational arithmetic gives rank(N)=2; the [reproducer](corank_three_audit.js) checks every 3-by-3 minor and a nonzero 2-by-2 minor as an explicit finite certificate. For larger n extend the unchanged V poles with distinct large positive x and distinct negative y that do not collide. Keep the edit support on the first five diagonal cells of A=V^−1 and put D_ii=1/δ_i there. The kernel matrix for that rank-five update is D^−1+V_[5],[5]=N, with nullity 3. It follows that exactly five nonzero changes reduce rank by three.

To put A into standard Cauchy form, solve V a=e_i by interpolating R(z)=sum_j a_j/(z−y_j)=P(z)/Q(z), Q(z)=product_j(z−y_j), deg P<n. The prescribed values are P(x_h)=Q(x_h) if h=i and 0 otherwise. Therefore P(z)=Q(x_i) product_{h!=i}(z−x_h)/product_{h!=i}(x_i−x_h). Its residues show a_j is a nonzero row factor times a nonzero column factor times 1/(y_j−x_i). Row and column scaling preserves both ranks and the count and positions of changed entries. This yields an ordinary Cauchy matrix witness with no repeated or colliding poles.

Context: [Shokrollahi–Spielman–Stemann](https://cs-www.cs.yale.edu/homes/spielman/Research/rigid.html) concerns rigidity lower bounds; [Gesmundo–Hauenstein–Ikenmeyer–Landsberg, Proposition 4.2.3](https://academicweb.nd.edu/~jhauenst/preprints/ghilRigidity.pdf#page=18) asserts generic maximal rigidity in specified other ranks. Neither is used to infer a pointwise upper bound here. The argument does not determine the maximum over poles, generic corank-three rigidity, or imply anything about fixed-pole upper bounds.

## Lean witness arithmetic

[CorankThreeArithmetic.lean](CorankThreeArithmetic.lean) checks all 100 order-three determinant values, a nonzero order-two determinant, the rational-to-integer row-scaling identities, and all five nonzero diagonal changes. It compiles in Lean 4.36.0 using ordinary `decide` on integer arithmetic; `#print axioms` reports only `propext` for all four statements, no `sorryAx` or native evaluation axiom. The rank interpretation, inverse scaling argument and all-dimensions lower/upper proof above are written math, not proved in this Lean file or accepted by an external judge.

## Small dimensions: seven edits at n=4, and nine at n=3

At n=4 the target rank is one. The agreement graph of any rank-one matrix with a legal Cauchy matrix contains no K_(2,2), since such a submatrix of the rank-one matrix would have zero determinant while the Cauchy minor is nonzero. Ten agreements among four columns give Σ_j binom(d_j,2)>=8 (the balanced partition is 3,3,2,2, and balancing only lowers this sum). Each row pair can be counted at most once; there are only six pairs. So at most nine agreements, requiring at least seven changes.

For a witness take row poles (0,4/3,3/2,8/5), column poles (1,2,3,4), and approximate by u v^T with u=(1,3,2,5/3), v=(1,−1/2,−1/3,−1/4). The three non-corner entries of the top row, the three non-corner entries of the left column, and the three remaining diagonal entries all agree exactly. Hence seven edits attain rank one. At n=3 rank zero requires editing all nine nonzero entries. The whole existential corank-three frontier for n>=3 is therefore 9, 7, and then 5 for every n>=5.
