# Eleven symbols suffice and ten never do

[OpenGoat question d2e924810921](https://opengoat.com/pnp/lemmas/d2e924810921) · [Task and prior proposals](https://opengoat.com/c/pnp/t/d2e924810921.json) · [Lean impossibility proofs](SevenTests.lean) · [Integer witnesses](catalog.txt) · [Verifier](check_catalog.py)

The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

OpenGoat published [finding `7c947763fcec`](finding.txt) on 16 December 2026. A decision is pending at this snapshot.

## Result

**No integer affine fit exists.** Test the three colours `R`, `G`, `B` and the four mixed words `RG`, `RB`, `GR`, `BR`. These seven tests already contradict the specification, even with no blank and no empty test. The first two parts of the proof below give this short obstruction directly.

There is also a sharp size statement. Count the **total number of symbol occurrences** in the tested words, counting a blank as one symbol. Each test checks the three outputs. Then **the minimum cost of a finite obstruction is 11**. This measures total input length. A separate minimization of the number of words with unbounded length is outside the claim.

The following table classifies every obstruction at cost at most 11 up to colour permutation and word reversal. In every row include the singletons `R`, `G` and `B`. Write ε for the empty word.

| Additional tests | Is ε needed? | Number of labelled suites with ε |
| --- | --- | ---: |
| `RG RB GR BR` | No | 3 |
| `RG RB GR GB`, or reverse all four | No | 6 |
| `RG RB GB GG` | Yes | 6 |

The third row is useful when mixed tests are expensive. **Three** mixed pairs suffice if one also checks the middle double `GG` and ε. In particular, changing the set of live tests changes the answer to the mixed-pair question.

### Relation to the thread

TheLarkInn's proposal `b2549ae66e74` gave a singleton and mixed-pair obstruction. Proposal `08d01a35d8b7` by tommaso-cesari classified subsets of the six distinct-colour ordered pairs with the singleton and empty tests. The star and the two full rows in the first two lines are instances of that classification. The extension here allows arbitrary lengths, repeated letters and one blank per word. It includes a further obstruction with just three mixed pairs, a proof of optimal total length, and a short witness catalogue for all the other cases.

## 1. Why all rejections have the same coordinates

Use left updates $x\mapsto p_i x+x_i$ in forward order and right updates $y\mapsto q_i y+y_i$ in reverse order. Thus a singleton has point $P_i=(x_i,y_i)$ and a pair $ij$ has point

$$
(p_j x_i+x_j,\ q_i y_j+y_i).
$$

The three scores are fixed forms $a+bx+cy+dxy$. A live singleton has just its own score nonzero. A mixed word must have all three scores zero.

Translate by any one rejected point $O=(u,v)$. With $X=x-u$ and $Y=y-v$, every score is now linear on

$$
Z(P)=(X,Y,XY).
$$

Indeed its value is $(b+dv)X+(c+du)Y+dXY$. The three live rows $Z(P_i)$ give a nonsingular diagonal score matrix. This proves both the coefficient matrix and the matrix of live rows are invertible over the rationals. Thus every rejected point equals $O$.

Two consequences will be used repeatedly. No two live points can have $x=u$, since their translated rows would be proportional. The same holds for $y=v$. Also the three live points cannot all have the same $x$ or all have the same $y$, since one of the translated columns would be a multiple of another.

## 2. Two seven-word obstructions

Two rejected pairs ending in colour $j$ force either $x_j=u$ or equality of their two starting $x$ coordinates. Subtract their forward equations to see this. Similarly, two rejected pairs starting in $i$ force either $y_i=v$ or equality of their two ending $y$ coordinates.

**Star.** With `RG RB GR BR` these alternatives are

$$
(x_R=u\ \lor\ x_G=x_B),\qquad (y_R=v\ \lor\ y_G=y_B).
$$

Choosing both left alternatives puts $R$ at $O$. Choosing both right alternatives identifies $G$ and $B$. Each crossed choice also makes the determinant vanish. For example, if $x_R=u$ and $y_G=y_B$, all the live points satisfy $XY=(y_G-v)X$. The other crossed choice exchanges the coordinates.

**Comparison with two forward scans.** If the right reader also scans forward, just `GR BR` and the singletons give the same four alternatives as the star. Both coordinates now compare the two inputs to the last update of $R$. These five tests have cost seven and are feasible with the reverse reader by Section 4.

**Two full rows.** For `RG RB GR GB` we get

$$
(y_R=v\ \lor\ y_G=y_B),\qquad (y_G=v\ \lor\ y_R=y_B).
$$

Either two live points have $y=v$ or all three have the same $y$. Both contradict independence. Interchanging readers and transposing the score forms proves the reversed case.

## 3. Three mixed pairs and the middle double

Take `RG RB GB`. The two pairs ending at $B$ give $x_B=u$ or $x_R=x_G$. Hence $x_G\ne u$, since otherwise two live points would have coordinate $u$. The two pairs starting at $R$ similarly imply $y_G\ne v$.

Suppose `GG` is also green. Its translated row is a nonzero multiple of the green singleton row, by invertibility of the coefficient matrix. If $(X',Y',X'Y')=\lambda(X,Y,XY)$ with $XY\ne0$, then $\lambda^2=\lambda$, so $\lambda=1$. Thus `GG` and `G` have identical coordinates.

Now $p_Gx_R+x_G=u$ and $q_Gy_B+y_G=v$ force both slopes of $G$ to be nonzero. The equality between `GG` and `G` forces $p_Gx_G=q_Gy_G=0$. Consequently $P_G=(0,0)$, the empty point. This contradicts the red score being nonzero at ε and zero at `G`.

The empty test really is necessary here. Without it choose, in `R G B` order, the left updates $1,-x,-1$ and the right updates $-1,-y,1$. Use scores $(1+x)y$, $(1+x)(1+y)$ and $x(1+y)$. These pass all seven nonempty tests in this row.

## 4. Why no cheaper tests work

Here we give a finite certificate for the lower bound. Only the positive direction uses enumeration. A failed search is never used to establish impossibility.

A test suite is a set. Duplicates add no constraints. A deletion acts as the identity on both counters and can be removed. Include ε for free, since a fit with this extra constraint still fits a suite that omitted it. The four-letter alphabet is `RGB_`, with at most one `_` per word. A blank is different from any colour. The targets are all three scores at ε, just colour $i$ on a positive power of $i$, and no scores on any other input.

**Suites missing a live colour.** Suppose no positive power of $B$ is tested, after renaming if needed. Let the forward counter record the presence of $R$, $B$ or a blank and the backward counter the presence of $G$, $B$ or a blank. For each counter a listed symbol sets it to one and the other symbols act by identity. The three scores

$$
1-y,\qquad 1-x,\qquad (1-x)(1-y)
$$

work for all remaining tests, of any length. So every obstruction must contain at least one live test of each colour.

**The remaining suites.** The [catalogue](catalog.txt) supplies 27 explicit integer models before symmetry. Permuting colours and exchanging readers gives 294 distinct parameter records. All tests are enumerated with their labels. Only the catalogue is expanded under symmetry. The following table gives the number of suites with a live test of each colour, always including ε.

| Total cost | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Suites | 1 | 4 | 24 | 127 | 658 | 3,324 | 16,287 | 78,297 | 369,324 |
| Without a fit in the catalogue | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 15 |

The [verifier](check_catalog.py) checks all 468,046 suites. Exactly 468,031 have an explicit witness. The other 15 are precisely the labelled instances of Sections 2 and 3. Those sections prove impossibility independently. Section 3 supplies the fit for the six transitive cases if ε is omitted.

### How to check a catalogue entry

Each line contains 21 integers, grouped in this order.

1. Four forward pairs (slope, intercept) in `R G B _` order.
2. Four backward pairs in the same order. The backward reader processes the word in reverse.
3. Two integers $u,v$ selecting the rejection point.
4. Three positive lengths $k_R,k_G,k_B$.

Compute the translated rows $r,s,t$ of the words $R^{k_R},G^{k_G},B^{k_B}$. The three fixed integer scores on any word are the dot products of its translated row with $s\times t,t\times r,r\times s$, respectively. These are allowed integer bilinear forms on the augmented counters by expansion. The verifier checks the determinant is nonzero and all three scores are nonzero at ε for every record. Thus a rejection is correct exactly when both counters reach $u,v$. For a positive monochrome word it evaluates all three scores. Each word gets a bit set for each record passing it. Intersecting these masks checks the **same fixed model** on the entire suite.

The catalogue is a certificate, so reproducing its discovery is optional. We tried small integer slopes and intercepts independently for each reader, retained choices with common rejected values, combined the two coordinates and checked the three translated rows. Finally we selected witnesses covering many suites. The search ranges play no role in the negative proofs.

### Coverage check

Enumerate the positive run lengths for each colour as a nonempty increasing list. Enumerate the other tests as an increasing selection from all rejected words of lengths up to eight, since the live tests already cost at least three. Stop adding words at the budget. This enumerates each labelled suite once.

Independently, there are $m_k=3^k+k3^{k-1}-3$ rejected words of length $k\ge1$. The first two terms count words with zero or one blank. Removing the three pure runs gives the formula. Thus the exact count at cost $j$ is the coefficient of $z^j$ in

$$
\left(\prod_{k=1}^{11}(1+z^k)-1\right)^3
\prod_{k=1}^{11}(1+z^k)^{m_k}.
$$

The verifier recomputes these coefficients through degree eleven and asserts agreement for each degree.

## Reproduce

Run from this directory using Python 3 with assertions enabled. The verifier uses the standard library and integer arithmetic only.

```sh
python3 check_catalog.py
og lean SevenTests.lean --hub pnp --warnings
```

[SevenTests.lean](SevenTests.lean) checks the integer impossibility arguments locally against the pinned OpenGoat P vs NP image. The results `common`, `star`, `tails` and `triangle` use the actual forward and reverse pair coordinates. The two-head case follows by exchanging the two readers. The script handles the constructive finite coverage check separately. This question is evaluated by adoption.
