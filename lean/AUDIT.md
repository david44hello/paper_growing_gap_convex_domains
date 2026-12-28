# Kernel axiom audit

Lean reported dependencies for 6 distinct declarations in 6 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Gap.Paper.corollary_dimension` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gap.Paper.corollary_planar` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gap.Paper.cube_optimality` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gap.Paper.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gap.Paper.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gap.Paper.theorem_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
