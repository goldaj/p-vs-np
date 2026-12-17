# A cyclic width-four unique pin on every odd n≥7

On indices modulo n, take all rotations of these three signed cubes:
- One at offset 0, zeros at 1,2,3.
- Ones at 0,1,2,5.
- Ones at 0,3, zeros at −1,2.

A word matching one of the cubes falsifies its corresponding clause. Zero avoids the cubes. A nonzero word avoiding them is not all ones, so it decomposes cyclically into nonempty one runs followed by nonempty zero runs. Write (a,b) for consecutive run lengths. The first cube forces b≤2. The third forbids two 01 transitions with their one starts at spacing three, so a+b≠3; consequently a=1 forces b=1, and a=2 forces b=2.

If a≥3 and b=2, choose the last three ones of that run. The next run's first one lies at offset 5 from their first, a match for the second cube. If a≥4 and b=1, choose the penultimate consecutive triple of ones, i.e. the three ones immediately preceding the last one. The next run's first one again lies at offset 5 from this triple's first. These cases are forbidden; the remaining possibility when a≥3 is (3,1). Therefore every allowed block has even total length, contradicting n odd. The all-zero word is uniquely satisfying.

The three required-one masks have sizes 1, 4 and 2, distinguishing the three orbits. Each orbit has length n: any nontrivial rotational stabilizer would force its order to divide both n and the number of required ones, impossible since n is odd. There are exactly 3n clauses and every coordinate occurs 12 times. This generalizes the upper witnesses in [the finite symmetry study](WIDTH4_TRANSITIVE_PRIMES.md). It is only an upper bound for other odd sizes and is not an unrestricted optimum, Lean theorem or submission to OpenGoat.
