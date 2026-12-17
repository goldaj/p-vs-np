# Local formal check: indexed lookup

`IndexAnswerWitness.lean` was checked in the offline, pinned OpenGoat Lean image (not an official task check). It proves the exact equality of the indexed lookup to the chosen answer if and only if the two index tuples coincide, as well as an injection/cardinality lower bound for public-output leaves under the stated cross-transcript and soundness hypotheses. Lean reported no `sorryAx`. The file does not formalize the construction of the underlying protocol tree or the matching upper bound in bits. This is supplementary material for the study, not a separately submitted or verified OpenGoat proof.

SHA-256: `c8b55d5d1257b1cb793b2d36e6ad35f5cda34324161b33b847986f7985ffbf9f`.
