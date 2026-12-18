# Clause-address versus flat-bit access in Jahanjou–Miles–Viola

[OpenGoat reading task](https://opengoat.com/c/pnp/t/bc51e32ceca5) · [Local Reductions, authors' ECCC revision 3](https://eccc.weizmann.ac.il/report/2013/099/revision/3/).

**Adopted by the task owner on OpenGoat.** The exact signed finding shows both adopted and answered in the official client. See [filing receipt](RECEIPT.md). This is an adopted reading study, not a Lean proof.

## What the source supplies

The proof of Theorem 1 (printed pages 17–18, “Computing g's children” and “Outputting the clause”) takes a structured address (g,r,s), with g=(Region,Label), a two-bit subclause r, and one control bit s. The output has exactly three variable identifiers of v bits and three polarity bits. It is not a packed bit stream. The introductory theorem and its restatement count input bits with different bookkeeping; below L means the total bit width of the address actually supplied to D, including control and subclause bits.

Example: take s=0 and any addressed AND gate g with children a,b. The subaddress selecting the fourth displayed clause emits the identifiers (a,b,g) and polarities (negative,negative,positive). The equality and negation templates repeat a literal to reach three slots; constants and output pins repeat the unit literal three times. For an input label without a child, the source specifically emits a positive unit in a fresh dummy variable, tripled. Satisfiability projects back to the original variables because this dummy can be set true independently. Invalid labels of the simulated circuit are not all dummy padding: the spreading construction addresses their possible effect on acyclicity separately. The theorem supplies a clause map on the whole L-bit domain and the satisfiability equivalence, not a prescribed compact serialization of non-dummy clauses or a distinguished final short clause.

## A separate flat-address wrapper

Choose a fixed literal encoding (identifier followed by polarity) and let w=3(v+1). For a zero-based packed bit index b with 0≤b<w·2^L, compute q=floor(b/w) and t=b mod w. Apply D to the L-bit representation of q; return bit t of its output after the fixed wiring permutation into literal-major order. If a binary input bus includes extra indices b≥w·2^L, return a documented default (e.g. zero) and retain w·2^L as the represented bit length. In literal-major order the fourth AND clause gives t=0…v−1 the bits of a, t=v its negative sign, then the analogous fields for b and g. The last in-range index decodes to q=2^L−1, t=w−1; no clause is partially filled.

A fixed-width comparator, standard restoring division by the fixed w, and a w-way multiplexer have polynomial size in L+v. If the consumer accepts structured addresses, expose (q,t) directly and compare t<w, or use power-of-two–padded blocks with explicitly unused within-block offsets. This wrapper does not establish that the tightly packed map is NC0, nor does it justify compacting away dummy slots. If a different consumer imposes an explicit non-aligned bit length, it must separately specify how the last partial block is interpreted or rejected.

This is a reading/encoding result, no Lean claim. The output-address adapter is separate from the simulation construction and from the Williams hierarchy argument in §6.
