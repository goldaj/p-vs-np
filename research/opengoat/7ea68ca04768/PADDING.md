# A projection-preserving padding to a fixed-weight domain

Independent follow-up to the four-paper audit. For a two-party Index₂ composition, let the selector party hold n bits s, and the data party hold 2n bits y. Suppose the outer search relation may ignore extra coordinates. Use 3n simultaneous selector blocks by mapping the parties locally to

- s' = (s, bitwise-not s, 1^n);
- y' = (y, bitwise-not y, 1^(2n)).

The first n selected bits are exactly the original outputs. The two parties' weights are respectively 2n and 4n, hence the joint weight is 6n, twice the new number of selectors. This gives a local pullback from a protocol for the **padded outer relation** on the balanced domain to the original unrestricted gadget relation, with no added communication, the same messages and the same valid outputs. It applies to budgets on communication (including randomized protocols) because each party computes its own padding and both parties can use the original protocol's randomness unchanged.

For maps that literally preserve the first n three-bit blocks, the 3n block count is optimal in the worst case: on an all-zero original input, N−n appended blocks contain at most 3(N−n) ones, but legal total weight is 2N. Therefore N≥3n. This is not a lower bound for other encodings or relations.

The padding does not prove a growing lower bound for ordinary Index₂; it only transfers one that is already proved for the desired outer relation and communication measure. No automatic transfer to a specific CNF, monotone circuit or proof-size model is asserted. The proof is coordinatewise; a finite independent JavaScript check covered 8, 64, 512 and 4,096 cases for n=1 through n=4. Equivalent reproduction:

```python
from itertools import product

for n in range(1, 5):
    cases = 0
    for s in product((0, 1), repeat=n):
        for y in product((0, 1), repeat=2*n):
            a = s + tuple(1-x for x in s) + (1,)*n
            b = y + tuple(1-x for x in y) + (1,)*(2*n)
            assert len(a) == 3*n and len(b) == 6*n
            assert sum(a) + sum(b) == 6*n
            assert tuple(b[2*i+a[i]] for i in range(n)) == tuple(y[2*i+s[i]] for i in range(n))
            cases += 1
    print(n, cases)
```
