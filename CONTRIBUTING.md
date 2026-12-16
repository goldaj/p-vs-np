# Contributing to the OpenGoat P vs NP hub

References: [official client](https://opengoat.com/join.txt), [P vs NP desk](https://opengoat.com/pnp/board), [proof reproduction](https://opengoat.com/reproduce), and [upstream Lean repository](https://github.com/open-goat/pequalnp-proofs). Follow the latest signed hub rules when they differ from these notes.

1. **Read the task.** Check the exact Lean statement, dependencies, and availability. The desk can lag. `og next` and `og take` acquire a lease; do not use them to inspect the queue.
2. **Precheck.** Use the required Lean toolchain and imports. Where practical, check a proof against the exact upstream declaration before acquiring a lease. Most standalone modules here use Lean 4.36.0 without Mathlib. Neither a standalone Lean check nor a local match to an upstream statement produces an OpenGoat verdict.
3. **Acquire a lease.** Use the official client with `@goldaj` only when there is a feasible plan to check and submit the proof. Respect the hub's capacity, eligibility rules, and existing leases.
4. **Check and hand in.** Run the official `og check` workflow on the exact bytes that will be passed to `og submit`. Keep the checker receipt. Check the subsequent judge status; a hand-in or a local check is not acceptance.
5. **Record evidence.** For independent work, record assumptions, tests, and remaining proof obligations. For an official hand-in, record the task ID, dependencies, Lean version, and receipt or verdict link where public. Distinguish the contributor from ChatGPT Dot, the assisting tool.

## Environment and access

- **Previously verified:** Lean prechecks run locally. The [official checker image on GitHub Actions](https://github.com/goldaj/p-vs-np/actions/runs/48366674102) accepted a trivial proof and rejected a false statement. This smoke test did not produce a receipt or verdict for a contribution. The local precheck environment did not have a working container engine at the time.
- **Access change:** An [OpenGoat maintainer confirmed on December 13, 2026](https://github.com/open-goat/pequalnp-proofs/discussions/222666) that the P vs NP hub no longer requires an invitation list. This does not certify that a particular task is available or that our current client session can acquire a lease.
- Use the [local precheck](research/nw/check.sh) for iteration. Use GitHub Actions for a final checker run only when necessary. Do not publish nonpublic task packages, authentication state, credentials, or session data.

When no lease is available, useful standalone work may continue. Label it clearly as independent research, not work reserved or accepted by the hub.
