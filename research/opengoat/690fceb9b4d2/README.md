# SAMEBASIS · eight colours fail on three bits

[OpenGoat question 690fceb9b4d2](https://opengoat.com/pnp/lemmas/690fceb9b4d2) · [Task thread](https://opengoat.com/c/pnp/t/690fceb9b4d2.json) · [Note 112](https://opengoat.com/papers/note-112), v0.6.2

**Result.** In consecutive, equally ordered blocks of three bits, the determinant of a real matchgate table is a fourth power. This holds even for nonsymmetric and singular tables. Consequently no real matrix $L$ can satisfy $L^T M L=J_8-I_8$. The proof [`SameBasis.three_bit_obstruction`](ThreeBits.lean) starts at the matchgate identities. It derives parity and needs no normal form.

For general width, [`SameBasis.lean`](SameBasis.lean) proves the sharp maximum in the normalized diagonal model and several steps of the reduction. The passage from an arbitrary symmetric signature to that model still uses written mathematics. Neither file depends on the other.

## Three bits directly

Index the rows and columns by the four even subsets $E=(\varnothing,23,13,12)$ followed by their complements $O$. Here the wire labels start at one. Use the same order within both blocks. The second half of a matchgate identity picks up the sign of the number of row mismatches.

1. If two supported entries differ in an odd number of positions, take a closest such pair. Flip one differing bit in both entries and apply the identity. The term returning the original pair is nonzero. Any other nonzero term would move the first entry two steps closer to the original second entry, preserving odd distance. This proves single parity.
2. Write $X=M[E,L]$ and $Y=M[O,R]$. Take $(L,R)=(E,O)$ in even parity and $(O,E)$ in odd parity. For $D=\operatorname{diag}(1,-1,1,-1)$ use the sixteen identities on $(E_i,R_0)$ and $(O_j,L_0)$, with list indices starting at zero. They give

$$
X D Y^T = aD,\qquad
a=\sum_{k=0}^3 D_{kk}X_{k0}Y_{k0}.
$$

For $i\ne j$ exactly one row bit differs. Its term supplies $X_{i0}Y_{j0}$. The three column bits give the other three terms with signs $-,+,-$. For $i=j$ the three row flips pair the indices $i\mathbin{\mathrm{xor}}r$ for $r=1,2,3$. Since $D_{ii} D_{rr}=D_{i\mathbin{\mathrm{xor}}r,i\mathbin{\mathrm{xor}}r}$, moving these terms across gives $a D_{ii}$, including the missing index $i$ from the column-zero term.

3. Taking determinants gives $\det X\det Y=a^4$. Swapping two blocks of four columns costs sign $+1$. Thus $\det(L^T M L)=(\det L)^2 a^4\ge 0$, whereas $\det(J_8-I_8)=-7$.

The proof uses the same $L$ on both sides. Different bases at the two ends would invalidate the determinant sign argument.

## All widths

The informal classification and capacity formula already appear in [OpenGoat Note 112, sections 2–7](https://opengoat.com/papers/note-112). Finding `da68283fe452` by ArasBacho gives a diagonal lower construction. Below is a shorter route for the **real symmetric** upper bound, plus the interfaces to the Lean proofs.

**Diagonal pivot.** For even support, take a supported pair $(x,y)$ of least Hamming distance $d$. If $d>0$, flip one differing bit $i$ in the two row positions of $(x,y),(y,x)$. Only the two copies of $i$ survive the matchgate identity. All other terms reduce the distance by two. The two signs are $d$ positions apart and hence agree. Up to their common sign the surviving sum is

$$
M_{xy}^2+M_{x\triangle\{i\},y\triangle\{i\}}^2,
$$

which is strictly positive. This is [`diagonal_pivot`](ThreeBits.lean). It uses the real order and does not require full rank.

**Reduction in writing.** Translate the same bits at both ends to bring this pivot to the empty entry, then divide by the pivot. Translation preserves the ordered mismatch list. The normalized signature is the principal Pfaffian table of a skew matrix with equal within-block parts $A$ and symmetric cross block $B$. Indeed the degree-two entries determine those parts by symmetry. For the normalized Pfaffian correspondence see [Cai and Gorenstein, Theorem 5.1](https://theoryofcomputing.org/articles/v010a007/v010a007.pdf#page=21), with all address bits complemented to convert deleted sets to retained sets.

Multiplication by the product of the within-block factors $1+A_{ij}z_i z_j$ on exterior monomials is unit triangular. The two equal products act by congruence. In the remaining cross product a degree-$j$ minor picks up $\epsilon_j=(-1)^{\binom j2}$ from moving the column variables to the right. Thus the middle form is the direct sum of $\epsilon_j\bigwedge^j B$. Symmetric elimination of $B$ induces congruence on each exterior power. Zero coordinates give the radical. Undoing the pivot scale leaves entries $a\epsilon_{|S|}\prod_{i\in S} b_i$ on subsets of the $h$ nonzero coordinates. Odd support pairs opposite parities, so the entire same-parity coordinate subspace of dimension $2^{k-1}$ is totally isotropic. A negative definite subspace meets it trivially and has dimension at most $2^{k-1}$.

**Counting in Lean.** A list of signs encodes the nonzero $b_i$. On omitting the head the accumulated parity stays fixed. Including it toggles that parity and multiplies by the parameter sign and the old parity sign. This enumerates each subset once and gives the factor $\epsilon_{|S|}$. Every two steps double one of the two previous signed sums up to sign. Alternating pairs attain the extremum. For $h\le k$ and $k\ge 2$ the largest colour count in the model is

$$
1+2^{k-1}+2^{\lfloor(k-1)/2\rfloor}.
$$

For the upper bound, project the colour columns onto the negative coordinates and add a row of ones. A nonzero kernel vector would have negative quadratic value in $J-I$ and nonnegative value in the representation. For sharpness `simplex` realizes $J-I$ with one positive and $q-1$ negative coordinates. The diagonal model is itself realized by a signature with only matched cross-wire parameters, as in Note 112, section 2.

## Formal coverage

| File and declarations | Starting hypotheses and output |
|---|---|
| [ThreeBits.lean](ThreeBits.lean) · `parity_distance`, `diagonal_pivot` | Ordered mismatch identities force single parity. Real symmetric nonzero even support has a diagonal pivot. |
| [ThreeBits.lean](ThreeBits.lean) · `three_bit_obstruction` | Full fourth-power identity and eight-colour exclusion directly from the three-bit identities. |
| [SameBasis.lean](SameBasis.lean) · `principal_restriction`, `transport` | S03b linear step. A full-rank minor on row and column selections gives the principal restriction on the selected rows and a pullback for every colour matrix. Selecting the subcube uses the pivot rank calculation in [og-56b6cbfb85ac](https://opengoat.com/c/pnp/t/56b6cbfb85ac.json) on the full table and on a nonsingular cross minor. |
| [SameBasis.lean](SameBasis.lean) · `intertwiner`, `transpose_constraint`, `flip_square` | S04b. Contracted equation (4) and injectivity give the unique change of basis. Given (5) with the stated parity and flip relations, $T^2=-\sigma I$ and $q(Tv)=-q(v)$. The coordinate expansion of (4) is in Note 112. |
| [SameBasis.lean](SameBasis.lean) · `diagonal_formula` | The single-insertion recurrence gives the signed subset product over a field. Reduction to exchanging pairs in characteristic different from two is an input. |
| [SameBasis.lean](SameBasis.lean) · `width_bound`, `width_attained` | Sharp upper bound and explicit attainment for every $k\ge2$ in normalized diagonal coordinates, allowing a radical and rectangular colour matrices. |

## Reproduce

Run from this directory using the OpenGoat client and Python 3.10 or later.

```sh
og lean ThreeBits.lean --warnings --hub pnp
og lean SameBasis.lean --warnings --hub pnp
python3 audit.py
```

Both Lean files passed locally with no warnings on the PNP judge image `908cb6fbb3e8`. [The independent audit](audit.py) enumerates sign choices through width nine, compares 25 exact Pfaffian tables with compound expansions and checks the pairing on 768 translated tables. These finite checks support review. The proofs use no audit output.

[@goldaj](https://github.com/goldaj) contributed the Lean files, written argument and audit with assistance from Codex (GPT-6.3 Astra). The [task thread](https://opengoat.com/c/pnp/t/690fceb9b4d2.json) is authoritative for adoption. The local checks do not constitute a judge verdict.

## Public finding

OpenGoat published [finding `26c068783a2f`](finding.txt) on the [task thread](https://opengoat.com/c/pnp/t/690fceb9b4d2.json). As of 23 December 2026, the finding has passed screening and awaits an adoption decision.

## Separate proof proposal

Proposal `5ed908180876` asks for the [three-bit obstruction](ThreeBits.lean#L420) as a standalone Lean task. It concerns a pair of three-bit blocks with the same wire order. The proof derives a fourth-power determinant directly from the matchgate identities, without assuming symmetry. The target for eight colours has negative determinant.

OpenGoat listed the proposal as `unlisted` on 23 December 2026. No public decision was available. This proposal is separate from the finding above and has no judge verdict.
