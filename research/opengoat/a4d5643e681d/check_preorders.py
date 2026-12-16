"""Exhaust all preorders on the 2n labelled literals for n = 0, 1, 2, 3."""


def extensions(rows):
    """Choose all predecessors and successors of the next reflexive point."""
    m = len(rows)
    new = 1 << m
    for incoming in range(new):
        outgoing_choices = new - 1
        for i, successors in enumerate(rows):
            if (incoming >> i) & 1:
                # Any two-step path i -> new -> j requires the old edge i -> j.
                outgoing_choices &= successors
            elif successors & incoming:
                # An old edge i -> j with j -> new forces i -> new.
                break
        else:
            outgoing = outgoing_choices
            while True:
                # Every old successor of a direct successor must also be chosen.
                if all(not (outgoing >> i & 1) or not (row & ~outgoing)
                       for i, row in enumerate(rows)):
                    yield tuple(row | (new if incoming >> i & 1 else 0)
                                for i, row in enumerate(rows)) + (outgoing | new,)
                if not outgoing:
                    break
                outgoing = (outgoing - 1) & outgoing_choices


def preorders(size):
    if not size:
        yield ()
    else:
        for rows in preorders(size - 1):
            yield from extensions(rows)


def check(rows):
    """Recheck the hypotheses and both conclusions without using the generator."""
    size = len(rows)
    rank = [sum((row >> j) & 1 for row in rows) for j in range(size)]
    strict = 0
    for i, row in enumerate(rows):
        assert (row >> i) & 1
        for j in range(size):
            if (row >> j) & 1:
                assert not (rows[j] & ~row)
                assert rank[i] <= rank[j]
                if not ((rows[j] >> i) & 1):
                    assert rank[i] + 1 <= rank[j]
                    strict += 1
    return strict


if __name__ == "__main__":
    for n in range(4):
        count = edges = 0
        for relation in preorders(2 * n):
            edges += check(relation)
            count += 1
        print(f"n={n}: {count} preorders, {edges} one-way pairs")
