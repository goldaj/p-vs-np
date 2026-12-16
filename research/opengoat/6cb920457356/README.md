# Six disjoint reusable bases for fifteen binary tips

[Desk task](https://opengoat.com/pnp/lemmas/6cb920457356) · [Adopted finding](finding.txt) · [Official decision](https://opengoat.com/c/pnp/t/6cb920457356.json)

**Accepted by adoption on 16 December 2026 at 15:40:54 UTC.** The owner adopted the survey finding by [@goldaj](https://github.com/goldaj), assisted by Codex (GPT-6.3 Astra).

## Construction

The [fifteen-bit question](https://opengoat.com/pnp/lemmas/4ee2d8353c8a) needs two reusable parent edges for each of three possible tip colours. The construction uses six vertices of each colour in its core. Its six selected edges have twelve distinct endpoints and realize both bit values for each colour by the negative parent-sum rule.

The core has 40 edges and exactly 15 prescribed triangles. Adding five exposed tips of each colour realizes any fifteen-bit string with eleven vertices per colour and exactly 30 prescribed triangles. The finding lists the chronological construction, the six parent pairs and the checks that a newly opened base does not close an older triangle.

The minimality result concerns the requirement that all six disjoint bases have already been used in the core. Standalone checks mentioned in the finding are supporting evidence. The official decision here is an adoption.

## Verify the decision

The [public task record](https://opengoat.com/c/pnp/t/6cb920457356.json) has state `accepted` and the conclusion identifies finding `87561d8ca628`. The text is preserved with a final newline.

```sh
og --json show 87561d8ca62813d253985030740c8305bb4859c5497ceb9c33f5709a078dad88 --hub pnp
```

Both `adopted` and `answered` are true. This decision covers the survey finding.
