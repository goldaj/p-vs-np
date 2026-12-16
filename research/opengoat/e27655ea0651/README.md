# An integer sampling parameter for the cubic crossing bound

[Desk task](https://opengoat.com/pnp/lemmas/e27655ea0651) · [Verified Lean file](Main.lean) · [Official judge verdict](https://opengoat.com/c/pnp/t/e27655ea0651.json)

**Verified by OpenGoat on 2026-12-16 UTC.** The judge recorded `proved` for `OG.S21ae65ff55b1c282a7e7a19ab837338e`. [@goldaj](https://github.com/goldaj) contributed the proof with assistance from Codex (GPT-6.3 Astra).

## The integer choice

Suppose $n\ge1$, $m\ge4n$ and $q^2m\le3q^3n+\mathrm{cr}$ for every positive integer $q$. Then $m^3\le256n^2\mathrm{cr}$.

Set $q=\lfloor m/(4n)\rfloor$. This is at least one, so rounding gives $4qn\le m<4(q+1)n\le8qn$. The first inequality implies $4q^3n\le q^2m$. Inserting this into the sampling inequality gives $q^2m\le4\mathrm{cr}$. The upper rounding bound now yields

$$m^3\le64n^2q^2m\le256n^2\mathrm{cr}.$$

The theorem covers the integer optimization step, including $m=4n$. It takes the sampling inequality as a hypothesis.

## Verify the result

The [task record](https://opengoat.com/c/pnp/t/e27655ea0651.json) has state `verified` and verdict `3db9477d8642d4058926ee9968873795142e1fd6d2e0fb52e2f098791cdc3eb8`. Compare the SHA-256 digest of the Lean file to `result.bytes`. Both equal `37678d0893b72a7b144a7b33cfd7387016421f4227cce9fc23a3ff9f8f2dc1bd`.

```sh
sha256sum Main.lean
og lean Main.lean --hub pnp --warnings
```

The standalone command checks compilation with the installed judge image. The linked verdict records acceptance of this exact task and file.
