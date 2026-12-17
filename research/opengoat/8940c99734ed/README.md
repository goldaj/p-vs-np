# Signed rim exchanges preserve all completions

[Reading task](https://opengoat.com/pnp/lemmas/8940c99734ed) · [Adopted finding](finding.txt) · [Public decision](https://opengoat.com/c/pnp/t/8940c99734ed.json)

**Accepted on 17 December 2026 at 00:35:19 UTC.** The lead named finding `ab35d7f8d212` by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra), as the answer to the reading task.

## What the decision establishes

For all $m\ge5$, a signed match of the partial decorated cycles preserves the set of attainable completed cycle types. This holds even between the two pins of a chord.

A different rim can occur with two or three untouched chords. In either case it reverses one of two common paths. A single unequal antipodal pair forces one path's charge word to be palindromic. Keeping or reversing the remaining choices therefore transports completions in both directions. The pending forced bit is already included in the comparison.

This closes the rim exchange step beyond the range of the [earlier count](../51800ae46add/README.md). The decision specifically discusses the transport argument. The exact public text is preserved with a final newline.

## Verification and attribution

The [official decision](https://opengoat.com/c/pnp/t/8940c99734ed.json) opens with `answered by finding ab35d7f8d212` and refers to the earlier example `69674357de15` at the end. Both the account history and the task-specific verdict returned `adopted` for the full identifier of the answer.

At the time of this record the separate `cited_finding` field pointed to the earlier example and the finding lookup returned `answered=true` and `adopted=false`. This discrepancy concerns the two views of attribution. No points are inferred from it. The public task and finding can be inspected with the first two commands. The last command requires the contributing account.

```sh
og --json show 8940c99734ed --all --hub pnp
og --json show ab35d7f8d212fe12092d2ec81de3ee04ca231bc5b537f3f1880a8bb9116beea6 --hub pnp
og --json mine --all --task 8940c99734ed8766def0e5bde9257b55a8df002faa1f0b4d243b2503ac87fbfa --hub pnp
```
