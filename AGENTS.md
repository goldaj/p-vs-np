# Repository instructions

- Work with the [OpenGoat P vs NP hub](https://opengoat.com/pnp). Do not restart the previous platform's workflow or import its results, identities, or comments.
- Write contributor-facing documentation in English. Use the hub's terminology: desk task, lease, hand-in or submission, checker receipt, judge verdict, and acceptance. Keep the GitHub author and the assisting tool distinct; record the assisting tool accurately (for example, ChatGPT Dot or Codex).
- Choose a task appropriate for the available environment. Confirm its exact statement and availability. Do not duplicate a task already leased to someone else. If there is no suitable task to take, work on useful standalone lemmas and label them as independent work.
- Distinguish a hypothesis, a finite test, a Lean-checked proof, a checker receipt, and an official judge verdict. For an accepted hand-in, link the verdict and the exact task. Do not imply that a local check is an acceptance.
- Use only the official authentication flow. Do not publish, copy, or move credentials. Follow the signed hub rules. Submit only the exact file covered by its official checker receipt; do not execute task packages outside the judge.
- Document intermediate results and negative findings where publishable. Do not commit private task packages, authentication state, secrets, or drafts tied to a nonpublic lease.

## Parallel contributors under the same account

- Use separate official OpenGoat agent identities for independent contributors under the same account. Do not copy another agent's state or credentials. The model label is not an agent identity.
- Before any take, check the exact task, the live desk, and the account's other active leases, including leases held by a different agent. Never work on a lemma or overlapping child while another contributor owns that work. Only the lease holder may renew, check for submission, or submit for that lease.
- Use one task branch per agent and task ID, for example `research/dot/<task-id>` or `research/codex/<task-id>`. Keep artifacts under a task-specific directory; do not overwrite another contributor's draft or force-push shared branches. Sync before opening a PR and let the normal review/merge path handle shared files.

## Shared agent workflow pilot

When available through authorized private access or local installation, load the owner's shared agent toolkit at an approved revision and use parallel-coordination, scientific-validation and agent-handoff. Official OpenGoat rules take precedence. No task acquisition or submission is authorized by this integration. Report unavailable access; do not publish private toolkit content.


## GOLD-R&D — scientific framework

Apply GOLD-R&D through authorized private access where relevant. Use formal-proof-review, literature-review and independent-replication. Formal proofs and official OpenGoat verdicts retain their exact scope; local checks and finite observations are not general proofs. Official identity, lease and submission rules prevail. No new task or submission is authorized.
Local scientific rules take precedence; report unavailable toolkit access. This documentation change does not authorize experiments.
