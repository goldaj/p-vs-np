# Deficit partitions for a 44-triple counterexample on ten vertices

We seek a family of 44 selected triples containing at least one triple from each four-set. From the 30 and 20 lower bounds after deleting one and two vertices, write a(v)=14−d(v) with nonnegative deficits summing to 8. Every degree-14 vertex has exact pair codegrees 4−a(v), since the individual lower bounds sum to its degree counted twice. Thus every deficit is at most 4.

Let H denote the h zero-deficit vertices, L the l positive-deficit vertices. For a vertex of deficit a, its degree is at most binom(l−1,2)+h(4−a): triples touching H each consume at least one exact cross pair. This analytically eliminates the positive-deficit partitions 44, 431, 422, 4211, 41111, 332, 3311, 3221 (each digit is one part). Another analytical exclusion is 32111. The deficit-3 vertex x must be incident to all six possible LLL triples and to five triples each using just one H vertex. Therefore every HHH triple is present to cover its 4-set with x. The 10 HHH triples force 10 HHL triples by exact H-pair codegree and 20 HLL triples by exact H degrees, leaving only 4 LLL slots, not six.

## Exact case 2222

Here h=6 and l=4. Let A,B,C,D be the numbers of triples of types HHH, HHL, HLL and LLL. Counting H degrees and H-pair degrees gives A+D=20; therefore the number of omitted HHH triples equals the number D of selected LLL triples. D is 1–4, because the four low vertices need coverage. For each low vertex x, its exact H-pair incidences sum to 12, equal to its degree; hence the number of HHL triples at x equals its LLL degree.

The included exhaustive Python checker chooses D, one orbit representative of the omitted HHH triples (all 6! permutations of H), and the fixed first D LLL triples (the permutations of L act as the symmetric group on its four triples). Every H pair needs as many HHL labels as the number of omitted HHH triples on that pair. For each assignment at the LLL-degree quotas, the checker completes HLL via a graph on L at each high vertex. The graph degrees come from exact cross codegrees 2 less the HHL usage. It checks all four-set types: HHHH by the retained HHH triples; HHHL by the label assignments on omitted HHH triples; HHLL by the two graph choices and the two possible HHL triples; HLLL by the graph choice or existing LLL; and LLLL since D is positive. No floating-point solver or external certificate is used.

Run `python3 deficit2222.py`. The output is 32 representatives (1, 3, 7, 21 at D=1,2,3,4), 8,080 admissible HHL labellings, and no completion. This is a finite exhaustive check, not a Lean theorem.

The positive-deficit partitions not excluded by the evidence here are 311111, 22211, 221111, 2111111, 11111111. The proven minimum interval remains [44,45]. No OpenGoat submission.
