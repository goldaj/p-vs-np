# Independent Lean check of the explicit F3 witness

Ran the standalone Small.lean (SHA-256 531cbc6b103fc97f4035a3534b46a284c6a58cb71bd184b7733077ed46130b18) on the installed OpenGoat PNP image pinned at sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb, with networking disabled. Lean 4.36.0 (build 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) exited 0 on the unchanged file. No OpenGoat hand-in or verdict.

- single_exact: one stated quadratic has exactly the selected nonzero triples. Axioms: propext, Quot.sound.
- two_quadrics_three_pieces: the union of three explicit simultaneous-zero pieces recovers the six-coordinate torus. Axioms: propext, Classical.choice, Quot.sound.

No sorryAx. The finite certificates use Lean's kernel-checked decide on three variables and propositional reasoning to compose the two blocks. This certifies the explicit upper bound (three pieces), not minimality, not the general dimension theorem, and not the odd-field classification.
