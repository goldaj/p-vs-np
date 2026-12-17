# Mixed fixed modular gates can share a modulus without increasing depth

- Contributor: `@goldaj`, assisted by Éclaire (ChatGPT Dot).
- Official decision: [OpenGoat task](https://opengoat.com/c/pnp/t/bff50a8e57ce.json) accepted; the lead cites our exact signed finding `1e9f337713e942f2495e401ffce8e9ae29c9be83d2e17d0ae148239df6a43b3e`.
- Evidence: [research report and reproducibility details](https://github.com/goldaj/p-vs-np/blob/research/dot/bff50a8e57ce/research/acc-mixed-modulus/REPORT.md).

The lead accepts the analysis for repeated source IDs: fixed moduli preserve gate count and depth, with wire payload increasing by at most max(a,b), separate from tags and length fields. No parser certificate or variable-modulus bound follows.
