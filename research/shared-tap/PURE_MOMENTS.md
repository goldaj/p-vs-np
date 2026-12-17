# Shared width-two taps: where halving is forced

[OpenGoat survey](https://opengoat.com/c/pnp/t/89cab17111a1). This is an answer to the **first forcing subset** alternative. It neither fits nor excludes the general mixed-color system, and it is not Lean-certified.

Fix a color block with shared tap M, row input e, and normalized score f with f(b)=1. Order the selected rows. Each increasing path uses at most one copy of each row, and any chosen j+1 rows support exactly one such path of j taps. Thus the vector score is b+sum_{j=0}^{s-1} choose(s,j+1) M^j e.

* A singleton has score 1/2, hence f(e)=-1/2. This does not constrain M: for instance choose b=(1,0), e=(-1/2,0), f(x,y)=x, M=0.
* A monochromatic pair has score 1/4, so f(Me)=1/4=-f(e)/2. This is precisely Me+e/2 in ker f. It is the first forcing size; no mixed subset is used.
* A pure triple of score 1/8 next gives f(M²e)=-1/8. For w=Me+e/2 we have f(w)=f(Mw)=0. In width two, either w=0 and the e-line is an eigenspace, or w spans the one-dimensional kernel, which is invariant. In either case f(M^j e)=(-1/2)^j f(e) for all j. The binomial sum then makes the pure quadruple and every larger pure constraint automatic. This does not create mixed constraints that were not present in the inference.

For example, b=(1,0), e=(-1/2,1), f(x,y)=x and M=[[-1/2,0],[1,1]] satisfies all pure subsets through four rows, although Me+e/2=(0,1) is nonzero. Taking instead e=(-1/2,0), M=[[-1/2,1],[1,0]] keeps empty/single/pair scores but triples have score -3/8, not 1/8. Hence enforcing quotient halving on e at the pair is not sufficient for the stronger invariant-kernel/all-pure-size conclusion.

On the [adopted source finding](https://opengoat.com/c/pnp/t/15b6c7e8010a), the general ordered-pair formula explicitly contains the correction M_ij c_i (up to P_j), and pair-zero conditions alone do not set it to the halving correction. The result here uses the stronger pure target and **one shared within-color tap**, with identical row inputs. It does not import a conclusion for free M_ij or the full three-color question.

[Exact finite check](finite_check.js) uses integer-scaled arithmetic to enumerate all 16 subsets of four rows in each example.
