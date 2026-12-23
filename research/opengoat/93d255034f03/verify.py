"""Verify the cross data and all positive witnesses using affine coordinates.

This short audit does not certify optimality or exclusions. For the exhaustive
check, regenerate the CSV with cross.cpp and compare the files.
"""
import csv
from collections import Counter
from itertools import product
from pathlib import Path


def zero(i, j):
    x, y = divmod(i, 5)
    if j >= 25:
        return x != j - 25
    slope, offset = divmod(j, 5)
    return y != (slope * x + offset) % 5


def rectangle(row_mask):
    selected = {i for i in range(25) if row_mask >> i & 1}
    columns = {j for j in range(30) if all(zero(i, j) for i in selected)}
    assert selected == {i for i in range(25) if all(zero(i, j) for j in columns)}
    return set(product(selected, columns))


def main():
    first = set(product([0, 1, 5, 6, 13, 23], [2, 4, 7, 8, 12, 19, 23, 24, 28]))
    second = rectangle(663584)
    zeros = {(i, j) for i in range(25) for j in range(30) if zero(i, j)}
    d = zeros - first - second
    assert (len(zeros), len(first), len(second), len(d)) == (600, 54, 48, 510)
    assert (11, 7) in d
    assert [r for r in range(7, 13) if not zero(r, 7)] == [8]
    cases = {(r, c) for r, c in zeros if 7 <= r <= 12 and zero(r, 7) and zero(11, c)}
    assert Counter(r for r, c in cases) == {7: 19, 9: 19, 10: 19, 11: 24, 12: 19}
    assert cases <= d
    seen = set()
    sizes = []
    positive = []
    with Path(__file__).with_name("cases.csv").open(newline="", encoding="ascii") as src:
        for record in csv.DictReader(src):
            rec = {k: int(v) for k, v in record.items()}
            r, c = rec["row"], rec["col"]
            assert (r, c) in cases - seen
            seen.add((r, c))
            cross = {(i, j) for i, j in d if not zero(i, c) or not zero(r, j)}
            sizes.append(len(cross))
            assert len(cross) == rec["cross"]
            masks = [rec[f"box{k}"] for k in range(1, 8)]
            if rec["max_area"] == -1:
                assert not any(masks) and rec["min_at_most_7"] == -1 and rec["leaves"] == 0
                continue
            assert all(0 < m < 2 ** 25 for m in masks)
            boxes = [rectangle(m) for m in masks]
            assert cross <= set.union(*boxes)
            assert all(box <= zeros for box in boxes)
            area = sum(map(len, boxes))
            assert area == rec["max_area"]
            positive.append((r, c, area))
    assert seen == cases
    print(len(seen), "crosses, size", min(sizes), "to", max(sizes))
    print("Explicit covers (row, column, total area):", positive)


if __name__ == "__main__":
    main()
