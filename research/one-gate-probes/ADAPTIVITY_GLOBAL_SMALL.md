# Adaptivity improves the worst mask on three inputs

In the [one-gate model](REPORT.md), the [two-input example](ADAPTIVITY_MINIMAL_GAP.md) shows a gap on a particular mask, but not after taking the worst mask for each algorithm. The smallest dimension with a strict worst-mask gap is three: at three queries the adaptive optimum is two and the fixed optimum is three.

| Inputs | q | Worst adaptive list | Worst fixed list |
|---:|---:|---|---|
| 2 | 0–4 | 3, 2, 2, 1, 1 | 3, 2, 2, 1, 1 |
| 3 | 0–4 | 10, 6, 3, 2, 2 | 10, 6, 3, 3, 2 |

On one input there are only two rows: with fewer than two probes one cannot branch to a later different query, so no gap is possible. At three inputs and three queries, specified mask 61 (rows 0,2,3,4,5 in little-endian bit indexing) witnesses the fixed maximum, while mask 23 (rows 0,1,2,4) witnesses the adaptive maximum. Query budgets are upper bounds. Masks with fewer rows can simply read them all.

[The standalone census](worst_cover_small.cjs) enumerates all masks and all fourteen truth tables at three inputs. Leaf cost is **not** generally the number of specified patterns. To compute it exactly, let each available blank pattern cover the specified restrictions with which that blank pattern is legal. The answer is the minimum number of these covering sets whose union contains every still possible specified restriction. This formulation is exact because a fixed leaf prints a list that must intersect the permitted blank patterns of every still possible specified input; it need not identify the hidden gate. For fixed queries, enumerate every allowed row set and maximize leaf cost by its recorded bits. For adaptive queries, recursively try every informative row and require both children to fit the budget, also permitting early stop. Thus no pruning assumption about distinguishing blanks is needed.

Two independently implemented set-cover recursions agreed for all small cases. This is a finite exhaustive result, not a general frontier at four inputs or a new OpenGoat submission.
