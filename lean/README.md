<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean’s kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_growing_gap_convex_domains/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Freitas and Gama's (2025) Growing Gap Conjecture Holds for Convex Domains

Dave Goel · [Paper, version 1](https://doi.org/10.5281/zenodo.25661362)

On every bounded nonempty open convex set in dimension d ≥ 2, a growing shift of the Neumann index preserves strict comparison with the Dirichlet eigenvalue at every positive rank. Its size before taking the integer part is a positive dimension-dependent constant times P (j/V)^(1−1/d), where P is perimeter and V is volume. No higher power works even on the unit cube. Each fixed bounded nonempty open set of finite perimeter has a surface-order count bound with a constant depending on the set. For every H > 0 and k > 0, bounded nonempty open sets in a slab of width H/k have a count gap of at least c V k^d with c > 0 depending only on d and H.

The registry comparison covers Theorems 1.1, 1.2 and 1.3 and both normalized shifts on convex sets. The proof of sharpness on the unit cube is included in the library and is outside this comparison.

## The six results

Write G(k) for the Neumann rank strictly below k² minus the Dirichlet count through k². Values are listed from index one with multiplicity. All sets here are bounded, open and nonempty. Unless a dimension is specified, d ≥ 2. In the shift formulas ωₘ is the volume of the m-dimensional unit ball.

| Result | What the theorem says |
| --- | --- |
| [Theorem 1.1](Gap/Proofs.lean) | For convex sets and k > 0 with k² at least the first Dirichlet eigenvalue, G(k) ≥ c P k^(d−1). For every j ≥ 1 the Neumann value at j + ⌊c′ P (j/V)^(1−1/d)⌋ is strictly below the j-th Dirichlet value. Both constants are positive and depend only on d. |
| [Theorem 1.2](Gap/Proofs.lean) | For each fixed set of finite perimeter, G(k) ≥ a P k^(d−1) at all k > 0. The positive constant a may depend on the set. |
| [Theorem 1.3](Gap/TrialSpectrum.lean) | Fix H > 0. If the set is in a slab of width H/k at k > 0, then G(k) ≥ c V k^d with c > 0 depending only on d and H. There is no perimeter condition. |
| [Section 1, Conjecture 2](Gap/Proofs.lean) | On convex planar sets, the strict comparison holds at every j ≥ 1 with shift ⌊C P √(j/(π V))⌋ for a universal 0 < C ≤ 1/2. |
| [Section 1, convex case of Conjecture 1](Gap/Proofs.lean) | On convex sets, the strict comparison holds at every j ≥ 1 with shift ⌊C d ω_{d−1} j^(1−1/d) / (2 ω_d^(1−2/d))⌋ for 0 < C ≤ 1 depending only on d. |
| Section 6, [count and shift bounds](Gap/CubeBounds.lean) and [sharpness](Gap/CubeResult.lean) | On the open unit cube in dimension d ≥ 2 each Neumann index through k² is at most the closed Dirichlet count plus C(1+k)^(d−1) for k ≥ 0. A shift preserving even a non-strict comparison satisfies p ≤ C j^(1−1/d) at every j ≥ 1, for C > 0 depending only on d. For any c > 0 and β > 1−1/d there are arbitrarily large j ≥ 1 for which the Neumann value at j + ⌊c j^β⌋ on the open unit cube strictly exceeds the j-th Dirichlet value. |

The [five compared statements](RegistryChallenge.lean) and all [six results in the library](Gap/Paper/Statements.lean) have no extra hypotheses. The solution declares no custom axioms and uses no assumed computer checks. [The audit](AUDIT.md) lists the kernel dependencies. Conjecture 1 on arbitrary bounded domains remains open. The uniform constants for convex sets carry no asserted rate of growth with dimension.

## Interpretation

The Dirichlet values use smooth compactly supported test functions. The Neumann values use finite-dimensional trials in the full weak Sobolev space. A lower bound on the open Neumann rank is expressed by quantifying over all its finite upper bounds. This includes infinite rank. The proofs work directly with the variational quantities. No separate equivalence with spectral projections of an abstract Neumann operator is claimed. For the cube the count bound holds at every real frequency k ≥ 0. The upper bound for a successful shift holds at every positive rank, including the terminal indices used in Section 6. The proof uses one-sided spectral estimates at integer radii. It does not assert the exact lattice formulas for both counts.

See [the reading guide](WHAT_TO_READ.md) for the definitions and proofs. [The source notices](THIRD_PARTY.md) separately credit the 2,212 TauCeti modules, 23 PaperLib modules and adapted passages. The [claim map](CLAIM_MAP.tsv) identifies all six declarations and the five selected for comparison.

## How to verify

Install Git and [elan](https://github.com/leanprover/elan). In this folder run

```sh
bash scripts/check.sh
```

The toolchain and dependency revisions are pinned. The first run needs network access for Lean and Mathlib. The check verifies the statement hashes, scans the sources, builds the proofs and audits the declarations. A successful run ends with `PASS Build, source scan and mapped declaration audit.` For a separate comparison, put the toolchain executables on the command path and run

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

The challenge is intentionally separate from the solution. The five open bodies in the challenge identify the goals that Comparator matches to the library.

## Rights

Copyright (C) Dave Goel 2026–now. The [root license](../LICENSE) applies CC BY-NC-SA 4.0 to the new Lean work and documentation in this distribution. Earlier grants and third-party licenses are preserved. See [third-party notices](THIRD_PARTY.md).
