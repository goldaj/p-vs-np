# Any support divisor with at most two lies

For a nonempty support of size divisible by d≥2, N≥2d, the exact deterministic query counts with respectively zero, one, or two lies (for d≥3 in the two-lie statement) are N−d, N−d+2, and N−d+4. The upper bounds are the greedy bound from [the general divisibility note](MULTIPLE_SUPPORT.md). A depth-three certificate is included, followed below by a uniform analytic strategy that avoids any finite computation.

In the stronger lower-bound game, the player wins automatically if the d+1 smallest coordinates no longer give all d-subsets within e lies. Otherwise those subsets share no common coordinate. With sorted zero-minus-one scores w and l positive replies, this automatic win condition is l+w2+…+w_(d+1)>e. It is monotone under further zero replies.

## Zero and one lie

Before N−d zero replies there are at least d+1 unqueried cells, giving the obstruction. For one lie, pad to q=N−d+1; the only all-zero terminal profile satisfying w2+…+w_(d+1)≥2 has d−1 zeros and all other scores one. Fewer zeros requires too many positive scores, while at least d zeros forces all N−d largest scores to be at least two, exceeding q. Thus on the proposed strategy's all-zero path every query was distinct. Change the penultimate reply to one; now the scores are one −1, d zeros and otherwise ones, with l=1. If the last query selects −1, return zero. If it selects zero, return one. If it selects a positive score, return zero. All three possibilities preserve the obstruction.

## Two lies

Let q=N−d+3. If w_(d+1)≥2 at the all-zero terminal point, the least possible sum subject to w2+…+w_(d+1)≥3 is at least 2(N−d)+1, exceeding q for N≥2d and d≥3. Thus there are only two terminal profiles: (d−2 zeros, one 2, otherwise ones) and (d−3 zeros, otherwise ones). One step back can have only (d−1 zeros, one 2, otherwise ones) or (d−2 zeros, otherwise ones). Two steps back, the candidates are (d−1 zeros, otherwise ones) and (d zeros, one 2, otherwise ones). Exclude the latter: its next query would have to select a zero if an all-zero reply is to reach an admissible predecessor. Instead answer one, leaving one −1, d−1 zeros and l=1, with one query left. Give a zero on a query to −1, a one on a query to zero, or a zero on a query to a positive score. The sum criterion is at most two in every case.

Thus three steps back the only possible profile has d zeros and otherwise ones, and four steps back has d+1 zeros and otherwise ones. Its first query must select a zero to survive a zero reply. Give one instead, so three probes remain with one −1, d zeros, N−d−1 ones, and l=1. The [small verifier](two-lies-any-divisor.mjs) finds an adversarial reply to every distinct-score query preserving the obstruction to depth three.

To bound d and N, removing arbitrarily many excess ones leaves the decision tree unchanged as long as at least 19 initial ones remain: over the next three queries at most three ones can move, and at most three ones can enter the first d+1 scores (initially those are all nonpositive). For d≥20, also remove d−20 initial zeros and reduce d by the same amount, until d=20 and N=40. At most three zeros can move so there are always abundant zeros of the same score; the copies being removed can always be taken from the first d+1 scores other than the minimum. Dropping these zeros from the sum and shrinking d leaves the threshold test unchanged. The retained zeros and ones cannot run out, so the set of available distinct scores is unchanged at every coupled step. For each d between 3 and 19 compare N>d+20 to N=d+20; check the rest individually. The verifier checks 171 representative states. The d=2 two-lie case has its separate terminal argument; no claim is made for all higher e or N<2d.

No Lean verification or OpenGoat verdict.

## Analytic last three replies

Let S mean one −1, d zeros and otherwise positive scores, with l=1. The adversary must keep l plus the sum of the d smallest scores excluding the minimum at most two.

- In S with three slots left, reply zero to a negative or positive score, one to a zero. The resulting cases are A (d+1 zeros, l=1), unchanged type S, or B (two −1, d−1 zeros, l=2), each with two slots.
- In A with two slots, reply zero to a positive score, then zero on the last query. If asked at zero reply one; one slot then remains with one −1, d zeros, l=2. At this last state reply one to a zero and zero otherwise.
- In B with two slots, a negative score receives zero and reduces to that same l=2 last state. A positive score receives zero, then a final zero is safe. A zero receives one, giving three −1, d−2 zeros, l=3; the final zero reply is safe. If it raises a zero to +1, the selected d-score sum is at most −2+1.
- In S with two slots, first give zero. A query to −1 produces A with one slot, on which a zero is safe. A zero query produces one −1, d−1 zeros, l=1; give one on a final zero score and zero otherwise. A positive query leaves S with one slot, on which a zero is safe.

Every described intermediate and terminal state meets the bound. A positive value used in the upper bound after losing a zero is a freshly created +1. This closes the lower bound for all d≥3 without relying on truncation or search.
