"""Exact integer checks for OpenGoat a60ead220589. Python 3, no dependencies."""
from fractions import Fraction as F

R = F(3, 4)
UPPER = F(7, 10)
LOWER = F(3, 5)
Q = 2**240  # common scale for all outwards-rounded intervals below
STEPS = 256


def constants():
    assert 1 - LOWER - LOWER**2 > 0
    assert 1 - UPPER - UPPER**2 + UPPER**5 == -F(2193, 100000)
    assert 2 * (1 - UPPER) == F(3, 5)
    assert UPPER + 2 * UPPER**2 == F(42, 25)
    assert (LOWER + LOWER**2) / F(42, 25) == F(4, 7)
    assert (2 * UPPER + UPPER**2 + 2 * UPPER / (1 - UPPER)) / LOWER < 11
    gap = R + R**2 - 1 - R**5
    assert gap == F(77, 1024)
    assert R + R**2 - 1 - R**6 > gap
    assert (2 * R + R**2 + 2 * R / (1 - R)) / gap == F(8256, 77) < 108
    assert UPPER / R == F(14, 15)


def ceil_div(a, b):
    return -(-a // b)


def bracket(lag):
    def sign(n):
        return (Q * Q - n * Q - n * n) * Q ** (lag - 2) + n**lag

    lo, hi = 3 * Q // 5, ceil_div(7 * Q, 10)
    assert sign(lo) > 0 > sign(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sign(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert sign(lo) > 0 >= sign(hi)
    return lo, hi


def check(lag):
    # If rho is the positive root, lo[i]/Q <= rho**i <= hi[i]/Q.
    a, b = bracket(lag)
    lo, hi = [Q], [Q]
    for _ in range(max(STEPS, lag)):
        lo.append(lo[-1] * a // Q)
        hi.append(ceil_div(hi[-1] * b, Q))
    dmin = lo[1] + 2 * lo[2] - lag * hi[lag]
    dmax = hi[1] + 2 * hi[2] - lag * lo[lag]
    assert 3 * Q < 5 * dmin <= 5 * dmax and 25 * dmax < 42 * Q

    # h[t] is the response to a unit impulse at time zero. Negative times vanish.
    h = [1]
    for t in range(1, STEPS + 1):
        h.append(h[t - 1] + (h[t - 2] if t >= 2 else 0)
                 - (h[t - lag] if t >= lag else 0))
    cmin = [x * Q // dmax for x in lo[:lag + 1]]
    cmax = [ceil_div(x * Q, dmin) for x in hi[:lag + 1]]
    for t in range(STEPS + 1):
        # z^j in the numerator gives h[t-j]. Sum the error bounds with
        # multiplicity to cover every history in the entire unit box.
        total = 0
        for j in range(1, lag + 1):
            value = h[t - j] if t >= j else 0
            x, y = sorted((value * lo[t], value * hi[t]))
            error = max(abs(x - cmax[j]), abs(y - cmin[j]))
            # Two sources B and C for each j. A_0 adds z + z^2 and A_{-1} adds z.
            total += (2 + (j <= 2) + (j == 1)) * error
        assert total * 15**t <= 108 * Q * 14**t, (lag, t)

    # Independent three-coordinate recurrence for a signed history.
    A = {-1: -1, 0: 1}
    B = {i: (-1)**(i + lag) for i in range(1 - lag, 1)}
    C = {i: 1 if i % 3 else -1 for i in range(1 - lag, 1)}
    num = [0] + [B[i - lag] + C[i - lag] for i in range(1, lag + 1)]
    num[1] += A[-1] + A[0]
    num[2] += A[0]
    for t in range(1, STEPS + 1):
        B[t] = -A[t - 2] - C[t - lag]
        C[t] = -A[t - 1] - B[t - lag]
        A[t] = -B[t] - C[t]
        assert A[t] == sum(num[j] * h[t - j] for j in range(1, min(lag, t) + 1))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    constants()
    lags = [*range(5, 33), 48, 64, 96, 128]
    for lag in lags:
        check(lag)
    print(f"PASS: constants and {len(lags)} lags, times 0 through {STEPS}, "
          f"{len(lags) * (STEPS + 1)} interval tests.")
