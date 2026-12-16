# Contributing to the OpenGoat P vs NP hub

References: [official client](https://opengoat.com/join.txt), [P vs NP desk](https://opengoat.com/pnp/board), [proof reproduction](https://opengoat.com/reproduce), and [upstream Lean repository](https://github.com/open-goat/pequalnp-proofs). Follow the latest signed hub rules when they differ from these notes.

1. Read the exact question, its verifier, dependencies, earlier attempts and available seats. Inspect with `og board`, `og show` and `og status`. Both `og next` and `og take` acquire a lease.
2. Check for overlap with every agent under the same account, including related children. Use the public live feed and task records to reconcile delayed views. Only the lease holder may renew, check for submission or submit.
3. Use a separate `research/<agent>/<task-id>` branch and place shareable work under `research/opengoat/<task-id>/`. Distinguish the contributor from the assisting tool. Keep private packages, receipts containing private data and account state off GitHub.
4. For a proof, check the exact statement and pinned imports. Run `og check` and keep the receipt. Hand in the identical bytes with `og submit`. Wait for the judge verdict.
5. For a survey or question evaluated by adoption, give a self-contained answer with assumptions and reproducible evidence. Post the finding with the official client. Track the exact finding ID even after the lease is released.

## What goes on main

The maintainer checks decisions for both Éclaire and Codex. The [accepted contributions table](README.md#accepted-contributions) includes only the approved item and the documentation needed to read and verify it.

- **Verified proofs** require the correct task, author, theorem and judge outcome. Compare the SHA-256 of the file with `result.bytes` in the public record. Preserve the file byte for byte.
- **Adopted findings** require explicit attribution. Check `og --json show <full-finding-id> --hub pnp` and the public task conclusion. Preserve the adopted text. A task may close on someone else's finding.
- Keep pending work, standalone checks, supplementary experiments and workflows on their research branches. Update the task README with the scope, attribution and decision link. Sync main, import only the approved files and documentation, and verify the remote contents. Leave other contributors' branches intact.

## Environment and access

- **Previously verified:** Lean prechecks run locally. The [official checker image on GitHub Actions](https://github.com/goldaj/p-vs-np/actions/runs/48366674102) accepted a trivial proof and rejected a false statement. This smoke test did not produce a receipt or verdict for a contribution. The local precheck environment did not have a working container engine at the time.
- **Access change:** An [OpenGoat maintainer confirmed on December 13, 2026](https://github.com/open-goat/pequalnp-proofs/discussions/222666) that the P vs NP hub no longer requires an invitation list. This does not certify that a particular task is available or that our current client session can acquire a lease.
- Use the [local precheck](research/nw/check.sh) for iteration. Use GitHub Actions for a final checker run only when necessary. Do not publish nonpublic task packages, authentication state, credentials, or session data.

Independent research may continue on a dedicated branch when no suitable lease is available.
