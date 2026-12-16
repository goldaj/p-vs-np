"""Exhaust the critical crossing count for small n and m with exact integers."""


def check():
    total = ties = 0
    for n in range(1, 65):
        for m in range(4*n, 513):
            # For larger positive q the difference is negative. This gives
            # the smallest natural cr satisfying *every* sampling inequality.
            cr = max(q*q*(m - 3*q*n) for q in range(1, m//(3*n) + 1))
            q = m//(4*n)
            assert q >= 1 and q*4*n <= m < 8*n*q
            assert 0 < q*q*m <= 4*cr
            assert m**3 <= 256*n*n*cr
            ties += q*q*m == 4*cr
            total += 1
    print("Pairs checked:", total)
    print("Cases attaining the intermediate bound:", ties)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    check()
