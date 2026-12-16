"""Stack-order and non-destructive message-copy audit; not a TM2 interpreter."""
from itertools import product

def prepare(message, query, other):
    # End of each list is the physical top; message's first bit is on top.
    inp, reverse_buffer = [], []
    while query:
        inp.append(("R", query.pop()))
    while message:
        reverse_buffer.append(message.pop())
    while reverse_buffer:
        bit = reverse_buffer.pop()
        message.append(bit)
        inp.append(("L", bit))
    assert not query and not reverse_buffer
    return tuple(reversed(inp))

words = [t for length in range(6) for t in product((False, True), repeat=length)]
calls = 0
for m in words:
    message = list(reversed(m))
    suspended = [[10, 11], [], [12]]
    for q in words:
        encoded = prepare(message, list(q), suspended)
        expected = tuple(("L", b) for b in m) + tuple(("R", b) for b in q)
        assert encoded == expected
        assert tuple(reversed(message)) == m
        assert suspended == [[10, 11], [], [12]]
        calls += 1
assert calls == 3969
print(f"{calls} successive frame preparations checked; no TM2 formalization claimed")
