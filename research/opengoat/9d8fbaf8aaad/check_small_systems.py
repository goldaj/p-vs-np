"""Finite audit of the common isotropic and common zero bounds over F2."""
from itertools import product

systems = translate_checks = 0
for n in range(1, 4):
    V = range(1 << n)
    terms = [v for v in V if 1 <= v.bit_count() <= 2]
    all_q = [tuple(sum((coeff >> j) & int(x & v == v)
                       for j, v in enumerate(terms)) % 2 for x in V)
             for coeff in range(1 << len(terms))]
    spaces = []
    for mask in range(1 << (len(V)-1)):
        W = [0] + [v for v in V if v and mask >> (v-1) & 1]
        if all(x ^ y in W for x in W for y in W):
            spaces.append(W)
    for m in (1, 2):
        for qs in product(all_q, repeat=m):
            best_iso = best_zero = 0
            for W in spaces:
                d = len(W).bit_length() - 1
                if any(q[x] ^ q[y] ^ q[x ^ y] for q in qs for x in W for y in W):
                    continue
                best_iso = max(best_iso, d)
                if not any(q[x] for q in qs for x in W):
                    best_zero = max(best_zero, d)
                # Compare the polarization equations on W with actual constancy.
                linear = {t for t in V if all(
                    (q[t ^ x] ^ q[t] ^ q[x]) == q[x] for q in qs for x in W)}
                direct = {t for t in V if all(q[t ^ x] == q[t] for q in qs for x in W)}
                assert linear == direct
                translate_checks += 1
            assert best_iso >= (n + m) // (m + 1)
            assert best_zero >= max(0, (n - 2*m + m) // (m + 1))
            systems += 1

assert (systems, translate_checks) == (4238, 41064)
print(f"{systems} quadratic systems; {translate_checks} translate checks passed")
