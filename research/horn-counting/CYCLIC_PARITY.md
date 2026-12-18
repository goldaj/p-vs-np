# Cyclic sparse definite-Horn model parity

**Result.** Deciding whether a finite definite-Horn instance has an odd number of satisfying assignments is ⊕P-complete even if every variable is the head of exactly one rule, each body has at most two variables, and each variable occurs at most three times in total. Cycles are allowed. This contrasts with the reverse-sweep [parity algorithm for acyclic unique heads](README.md). Membership in ⊕P is immediate by guessing the assignment, then accepting exactly satisfying assignments.

## From directed kernels to unique-head Horn

For a loopless directed graph use one variable per vertex v and the rule with head v and all in-neighbors of v as its body. Inclusion-exclusion over violated rules counts Horn models. Modulo two, a consistent selected violation set contributes one iff its forced true/false bits cover all variables: an uncovered bit supplies a factor of two. Selecting a rule forces its own head false and each predecessor true. Consequently consistent selections covering all vertices are exactly independent vertex sets S with an outgoing arc from every vertex outside S to S. In graph terminology these are kernels. The parity of the Horn count equals the parity of the kernel count. An empty body is a fact and is allowed.

## A parsimonious kernel construction of in/outdegree at most two

An indicator k(v) of membership in a kernel obeys k(v)=NOR({k(w): v→w}). This single equation is equivalent to independence and domination at v. Start with an arbitrary CNF formula.

1. For each variable create a digon for its positive and negative literal. Its two possible states choose exactly one endpoint. All subsequent arcs touching the digon are incoming to it, so they do not restrict that choice.
2. Copy each chosen literal bit to uniquely read leaves in a reverse binary tree. Every link from a child bit back to the parent bit consists of two consecutive one-input NOR vertices, implementing two negations. A single such link attaches the root to the literal vertex; binary branching thereafter uses at most two incoming arcs at each internal bit, and each clause reads its own leaf. Every copy is determined once the variable vertices are fixed.
3. Compute each clause's OR with a read-once binary tree of NOR and unary NOT gates, pointing from an output vertex to its inputs. This is acyclic toward the already fixed leaves. For an empty clause use a constant-false vertex (a unary NOR of a sink).
4. For each clause add a directed triangle a→b→c→a and one more arc from a to the clause's OR vertex. If OR is true, the unique consistent triangle assignment is a=false, c=true, b=false. If OR is false, the odd cycle of negations has no consistent assignment.

Thus satisfying assignments of the original CNF are in bijection with kernels of the resulting graph. Each vertex has both indegree and outdegree at most two: the literal uses one incoming arc from its digon and at most one from the copy tree; gates have at most two inputs and at most one consumer; clause vertex a has only two outgoing arcs. Hence the Horn body size and total occurrence bounds follow. This is a parity-preserving polynomial reduction from parity SAT. [Chvátal's kernel reduction](https://users.encs.concordia.ca/~chvatal/kernel.pdf) supplies classical background on the decision problem; the explicit gadgets above give the degree bounds and parsimonious property used here.

## Checks and scope

`node verify-kernel.mjs` exhaustively enumerates kernels and Horn assignments for ten small source CNFs, checks indegree/outdegree constraints, and compares with the source SAT count and parity. It includes an empty clause, repeated literals, and multiple reads of one literal. The mathematical argument, not the finite checks, gives the unrestricted claim. No claim of a Lean certificate, OpenGoat submission, or progress on resolving P vs NP itself.
