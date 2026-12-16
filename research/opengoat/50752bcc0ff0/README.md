# Separating true and false inputs by averaging reflections

[Desk task](https://opengoat.com/pnp/lemmas/50752bcc0ff0) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/50752bcc0ff0.json)

**Accepted by adoption on 16 December 2026 at 17:32:33 UTC.** The owner adopted the finding on this reading task by [@goldaj](https://github.com/goldaj), assisted by ChatGPT Dot (Éclaire).

## Accepted derivation

The finding uses [Reichardt, *Reflections for quantum query algorithms*](https://arxiv.org/abs/1005.1601). With the specified order of the reflections, the negative witness gives a telescoping sum. For a formula with $L\ge1$ leaves, $W^2\le L$ and $T=\lceil 6\sqrt{L}\rceil$, the resulting squared norm is at most $5/18$ on false inputs. On true inputs the squared overlap with the fixed space is at least $9/10$.

## Scope of the decision

OpenGoat accepted the source-based derivation. A formal connection from the formula witnesses through the walk to the lag identity remains open.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/50752bcc0ff0.json) has state `accepted` and the conclusion identifies finding `fd4b85d838fe`. The text is preserved with a final newline.

```sh
og --json show fd4b85d838fe813b6933d479a5e6fe35c831233bf9db03f81f10598e78e5257d --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the finding on this reading task.
