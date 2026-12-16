"""Check one residue witness. Passing does not prove or refute the OpenGoat task."""
E = {5, 9, 12, 17, 20, 24, 34, 66, 96, 130, 160, 192}
B1 = {13, 21, 25, 28, 98, 162, 194}
B2 = {7, 11, 14, 19, 22, 26, 42, 52, 74, 84, 100, 104, 112, 138, 148, 164, 168, 176, 196, 200, 208}
def val(s):
    return (1 + sum(e & s == e for e in E)
            + sum(t & s == t for t in B1)
            + 2 * sum(t & s == t for t in B2)) % 3
assert len(E) == 12 and all(e.bit_count() == 2 for e in E)
assert not (B1 & B2) and all(t.bit_count() == 3 for t in B1 | B2)
assert 3 not in E
assert all(sum((e >> i) & 1 for e in E) == 3 for i in range(8))
for s in range(256):
    if s.bit_count() == 2:
        assert (sum(s & t == s for t in B1)
                + 2 * sum(s & t == s for t in B2)) % 3 == int(s in E)
    assert val(s) != 0
    assert (val(s) + val(255 ^ s)) % 3 == 0
assert val(0) == 1 and val(255) == 2
print("Checked all 256 masks: the mod-3 relaxation is feasible.")
