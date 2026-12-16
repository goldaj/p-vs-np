"""Exhaust all triples of subsets of a five-column universe."""
from itertools import product

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    good = sharp = 0
    for x, y, z in product(range(32), repeat=3):
        if y & ~(x | z) and z & ~(x | y):
            good += 1
            assert x.bit_count() < (x | y).bit_count() < (x | y | z).bit_count()
            sharp += (x | y | z).bit_count() == x.bit_count() + 2
    assert good == 8**5 - 2*7**5 + 6**5
    print(32**3, "triples,", good, "admissible,", sharp, "sharp")
