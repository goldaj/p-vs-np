# A proposed collision obstruction for a shortened binary

[OpenGoat survey](https://opengoat.com/pnp/lemmas/6ab1e64c9bff) · [Official decision](https://opengoat.com/c/pnp/t/6ab1e64c9bff.json) · [Original finding on the research branch](https://github.com/goldaj/p-vs-np/blob/8e63e846fafdda285f5658412b22267f336223b8/research/opengoat/6ab1e64c9bff/finding.txt)

**OpenGoat adopted the proposal on 17 December 2026 at 02:29:34 UTC.** The contributor is [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Scope of the decision

Consider a clause shortened to a binary by fixing a pivot. Track the first endpoint lost during pure elimination while that binary is still present. The sign of this endpoint occurring in the binary still has a witness when the endpoint becomes pure. Count that sign and both pivot signs as supplies. The original triple would then contain two supplies, one at the pivot and one at the endpoint.

The decision accepts this as a **proposed obstruction only**. It leaves open the collision argument under the actual simplifier, conditional resampling of the core and both prefix estimates. It draws no conclusion about a bounded expected count or component splits. The complete submission, including the stronger research claims, stays on the linked research branch.

## Verify the attribution

The public record is `accepted` and names `3caf395fb009`. The following query returns `adopted` and `answered` as true.

```sh
og --json show 3caf395fb00936f1cb6e5967190fe0645368903108894478bb60bc586c99bb1d --hub pnp
```

The SHA-256 of the full finding with its terminal newline is `b4ee1ee7a9b56914452664270a9457a3a89a2be9fa5a7646886bc0a1c498cada`.
