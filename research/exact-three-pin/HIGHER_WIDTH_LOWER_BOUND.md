# Unique-assignment exact-width CNF: higher-width lower bounds

Let n≥k≥4; the k variables of a clause must be distinct. A uniquely satisfiable exact-width-k CNF needs at least **n+k+1** clauses. Independently, the optimum at n=k,k+1,k+2 is **2^k−1, 2^k, 2^k+1**, respectively (the small-dimension result holds already for k≥2). These are analytic arguments, not Lean certificates or OpenGoat submissions.

## Width-dependent additive lower bound

Normalize the unique satisfying assignment to all zeros. A *forbidden cube* is the pattern falsifying a clause. Each of the n one-hot assignments must match a different clause, whose cube requires its owner to be one and k−1 other variables to be zero. Mark one such clause per owner. Assume there are exactly k extras (pad by repeated clauses if fewer). Call an extra cube *pure* if it requires k ones. Other extra cubes require at least one zero, and no extra cube requires k zeros.

**First-terminal charging.** Take A to be the union of extra supports. A seed is a zero set contained in A that avoids all extras. Iteratively zero any owner whose k−1 zero dependencies are already zero. If this process ends without inserting any new member of A, the resulting assignment satisfies every clause; it is a second model whenever the seed omitted some member of A. Fix the first new member v of A in a successful run. Expand v's fixed dependencies through nonmembers of A, stopping at A. A cycle among the expanded nonmembers would prevent v from firing first, since none of them was seeded. Otherwise a deepest expanded variable has k−1 distinct dependencies in A (or v itself does). These fixed dependencies must belong to every seed for which v can be first. Thus v handles at most one seed of size k−1.

**Two or more mixed extras.** With t≤k−2 pure extras, if t=0 then all ones is another model. Otherwise choose one fixed zero prerequisite from each of the k−t mixed cubes. The union B of those choices has size at most k−1. For each pure support pick one zero outside B, possible because it has k distinct variables. Keep every other variable one. This avoids every pure cube, every mixed cube (its chosen prerequisite remains one), and every mandatory cube (at most k−2 zeros). Contradiction.

**One mixed extra.** The [one-mixed proof](ONE_MIXED_HIGHER_WIDTH.md) excludes this case. It uses first-terminal charging and counts the seeds that avoid the one mixed cube.

**All k extras pure.** If the supports are disjoint, there are k^k transversal seeds, all of size k. For a first new terminal v, its k−1 fixed dependencies described above allow at most k of these seeds: if the dependencies repeat a support no seed works; otherwise only one support remains to choose from. There are k² terminals, so charging would imply k^k≤k³, impossible for k≥4.

If some supports intersect, no point may belong to three supports and there cannot be two vertex-disjoint edges in the support intersection graph. Either event would provide a hitting seed of size at most k−2, making a second model immediately. Pick x in an intersecting pair. No other support contains x; the k−2 remaining supports are pairwise disjoint. The seeds consisting of x plus a transversal of those remaining supports all avoid the extras and have size k−1. There are k^(k−2) such seeds, whereas |A|≤k²−1. First-terminal charging is impossible since k^(k−2)≥k². This exhausts the cases.

## Small-dimension optimum

There are 2^n−1 points to cover with forbidden cubes of size 2^(n−k). At n=k this gives the exact answer, by excluding every point except zero. At n>k the volume bound is 2^k. For n≥k+2 it cannot be attained: if m=2^k, coverage multiplicity M is zero at 0, two at one other point x, and one everywhere else. Then M−1=δ_x−δ_0 has degree at most k in the Boolean Fourier basis, since it is a sum of width-k cube indicators minus a constant. For every set S of more than k coordinates its coefficient must vanish, so χ_S(x)=1. With S=[n] and S=[n] minus each single coordinate in turn, this implies x=0, contradiction.

At n=k+1, tile by edges parallel to the lowest bit, then replace the edge (0,1) with (1,3). This uses 2^k edges and covers exactly every nonzero point, with one overlap. Lift the clauses to n=k+2 and add a single width-k clause excluding new bit 1 whenever a fixed set of k−1 old bits is zero. Since the old solution is forced to be zero, the new bit is forced too. This matches the lower bound. The same extension gives the general upper bound n+2^k−k−1, but equality for n>k+2 is not claimed.

In particular for k=4 the exact counts at n=4,5,6 are 15,16,17. A direct enumeration of coverage checked the n=k+2 construction for k=2 through 10; the lower bounds are by the arguments above.
