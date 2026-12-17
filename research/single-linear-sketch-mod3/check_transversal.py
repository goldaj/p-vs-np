from itertools import combinations

checked = 0
for n in range(1, 8):
    for h in range(1, n + 1):
        blocks = [sum(1 << j for j in c) for c in combinations(range(n), h)]
        for m in range(1, min(3, len(blocks)) + 1):
            for family in combinations(blocks, m):
                tau = min(s.bit_count() for s in range(1 << n)
                          if all(s & b for b in family))
                for d in range(n + 1):
                    covered = all(any(not (s & b) for b in family)
                                  for s in range(1 << n) if s.bit_count() == d)
                    assert covered == (d < tau)
                    checked += 1
assert checked == 161703
print(checked)
