"""Seek a counterexample with one distinguished read and binary old addresses."""
from itertools import product


def last(a, w, j, i):
    return (j < i and w[j] and a[j] == a[i]
            and all(not w[k] or a[k] != a[i] for k in range(j+1, i)))


def main():
    attempts = reads = stores = hits = 0
    for m in range(7):
        for a in product(range(2), repeat=m):
            for w in product((False, True), repeat=m):
                for i in range(m):
                    for bi in range(m+1):
                        attempts += 1
                        # All stores are renamed by their indices, even at i.
                        if w[i] and bi != i:
                            continue
                        if not any(bi == h and last(a, w, h, i) for h in range(i)):
                            continue
                        reads += 1
                        for j in range(i):
                            if w[j]:
                                stores += 1
                                hits += int(j == bi)
                                if (j == bi) != last(a, w, j, i):
                                    raise AssertionError((a, w, i, bi, j))
    print('read and slot candidates', attempts, 'admissible', reads)
    print('earlier stores', stores, 'equal new slots', hits)
    assert 0 < reads == hits < stores


if __name__ == '__main__':
    main()
