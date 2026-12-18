# Local Lean check: a binary NAND edge in Hadamard bases

For a field of characteristic different from two and nonzero (a), neither pair ((a-b+c,a+b-c)) and ((a+b+c,a-b-c)) can vanish simultaneously. Adding either pair gives (2a). These are the two parity-pair tests for the entries of the Hadamard transform of a two-bit edge with entries (a,b,c,0).

[NandHadamard.lean](NandHadamard.lean) checks only this last algebraic step. It does not formalize the basis classification, graph hypotheses, or any finite-field census.

Verified offline in the pinned OpenGoat image `sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb` with `lean` (exit 0). Source SHA-256: `57265ed512edfd00f186cc2168dee432747da3199c0762f50800124ae45412a5`. Lean lists the standard axioms `propext`, `Classical.choice`, and `Quot.sound` and no `sorryAx`. This was a standalone compilation, not a task check or submission.
