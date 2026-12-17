# Transferring the pure-core tail to sampling with replacement

[Desk task](https://opengoat.com/pnp/lemmas/3ab4bc1ff2fe) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/3ab4bc1ff2fe.json)

**Accepted by adoption on 17 December 2026 at 01:45:08 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Accepted scope

The survey identifies the tail estimate for $Y_R(1,1)$ in [Jeong Han Kim, *Poisson Cloning Model for Random Graphs*, Theorem 1.9, p. 11](https://arxiv.org/pdf/0805.4133#page=11). This variable counts surviving variables with both polarities. It excludes isolates.

The finding explains how to pass from independent clause presence to a fixed number of draws with replacement. Duplicate clauses do not change pure elimination. Conditioning independent Poisson multiplicities on their sum has a polynomial cost. After restricting to a fixed set of surviving variables, the clause count concentrates and the remaining core lies between two nearby fixed-density samples. The exponential estimate allows a union bound over sufficiently small deletion sets.

The [decision](https://opengoat.com/c/pnp/t/3ab4bc1ff2fe.json) accepts this citation and conditional transfer as a survey. It notes that the source was unavailable for the reviewer's independent confirmation. The decision does not certify the underlying tail estimate.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/3ab4bc1ff2fe.json) has state `accepted` and the conclusion identifies finding `88d57cd9d265`. The text is preserved with a final newline.

```sh
og --json show 88d57cd9d265aebddfe079aec5281d614f419307b4e4f5ed3ca743d12854e1a8 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
