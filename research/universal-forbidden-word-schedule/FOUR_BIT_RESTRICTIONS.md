# Four-bit restrictions force a stronger global lower bound

Follow-up to [W(4,4)=8](FOUR_BITS.md) and [the layered upper construction](GENERAL_UPPER.md). For k≥4, every such universal schedule satisfies **W(4,k)≥2k**. If it contains a label used only once, its length must be at least **3k−4**.

Fix any four coordinates and put all three forbidden words on the corresponding four-bit face with the other coordinates fixed to zero. Bypass every test of a fixed coordinate by following its fixed edge until reaching a surviving state or sink. The start can be compressed the same way. All surviving labels are in their original order, edge direction stays forward, and the same restricted label sequence must realize every triple on the face. The four selected labels therefore have at least eight total occurrences by the exact four-bit result.

Every label is needed, and the previous XOR-face argument excludes two singletons. With no singleton, summing multiplicities gives at least 2k. With exactly one singleton, there can be at most two labels of multiplicity two, because a singleton and three doubletons would violate the preceding four-label inequality. The minimum possible length is 1+2+2+3(k−3)=3k−4. The layered upper construction has exactly one singleton label and attains that bound. Thus it solves the singleton class exactly.

For k=5 the unrestricted optimum is 10 or 11. The only possible length-ten schedules have both occurrences of each of the five labels present. Up to renaming there are 10!/(2^5·5!)=945 such schedules. No decision for these schedules is claimed. The argument relies on the earlier exhaustive finite base; it is not a new Lean theorem or an OpenGoat hand-in.
