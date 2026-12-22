# A disjoint cut for the seven-bit cubic table

[OpenGoat task](https://opengoat.com/pnp/lemmas/2d8d9080f55b) · [Task record](https://opengoat.com/c/pnp/t/2d8d9080f55b.json) · [Lean proof](Gap.lean) · [Exact split envelope](split.json)

## Scope

The original final disjunction chooses one of three positions, 55, 87 or 103, and fixes the other five listed weight-five values to 16. The all-16 case satisfies all three alternatives.

The Lean proof excludes the value 2 at **each** of those three positions. Apart from the original pointwise bounds, it only needs the seven fixed signs, the empty value, the cubic moment test and the order on 111, 123 and 125. It does not need the six aggregate inequalities to exclude 2.

There are now four disjoint cases. In each of the first three, exactly one of 55, 87 and 103 is either 4 or 8, and the five other positions are all 16. In the last case all six positions are 16. All earlier hypotheses of the parent are retained. The cut proves that the four exclusions imply the parent. The residual exclusions still need proofs.

## Reviewing the nine certificates

The cube has 64 squarefree monomials of degree at most three. For every integer weight list in the file, the kernel checks that the signed incidence sum on each of these monomials is zero. The hypothesis on the table forces the same weighted sum of its entries to vanish. The indicated bounds force it to be strictly positive.

- If either 55 or 87 has value at most 2, the two ranges for the value at 111, at most 8 and at least 16, both give contradictions.
- If 103 has value at most 2, the successive certificates force the value at 127 to be at least 16, at 63 to be at least −4 and at 123 to be at least 16. The two ranges for 47 then both give contradictions.

Local linear programs suggested the weights. Every weight and every discrete implication is checked in Lean using integer arithmetic. Reproducing the proof needs no optimizer.

## Reproduction

```sh
sha256sum Gap.lean split.json
og lean Gap.lean --warnings --hub pnp
```

The local Lean check passed with zero warnings. The UTF-8 bytes of `Gap.lean` are exactly the decoded `lean` field of `split.json`. SHA-256 digests are `07a529c84ae909c0b6523d3b1c7b3b2d093b469d61efb53a5725f348179655ac` and `6ad1545c5cdfc8e3da658bc27d781fa648b7617a92c8cd321dec3da46f095868` respectively.

Contributed by [@goldaj](https://github.com/goldaj) with assistance from Codex (GPT-6.3 Astra).

## OpenGoat status

The standalone Lean file passed locally. The signed client is checking the split envelope. There is no official decision at this snapshot.
