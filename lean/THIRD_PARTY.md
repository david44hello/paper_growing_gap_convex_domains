# Sources, adaptations and rights for the growing gap proof

Version 1 · Lean 4.37.1

The 13 files in `third_party/PaperLib/Geometry/Riemannian/HeatKernel/` come from [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Geometry/Riemannian/HeatKernel) at commit `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7`. They retain their copyright, contributor notices and references. See [the Apache 2.0 licence](../third_party/LICENSE-PaperLib). This is the import closure of `DomainKernelProperties` within PaperLib. Twelve files are unchanged. `DomainMinimality.lean` extends the supersolution comparison to allow a compact negative region and require the differential inequality only in the open set. It retains the original comparison theorem as a consequence. The modification is marked in the file.

Ten additional unchanged PaperLib modules at the same revision provide the sine and cosine arguments and their dependencies. They are in `third_party/PaperLib/Analysis/` under `PDE`, `Fourier/SpectralBarron` and `FixedPoint`. These sources retain their original terms. Of the 23 PaperLib files, only the heat kernel comparison file described above has changed.

The 2,212 modules under `third_party/TauCeti/` are a source subset of [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) at commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`. They retain their contributor notices. In `Analysis/Calculus/Sard/VanishingDerivative.lean` one sentence about differentiability was reworded in a comment. This change is marked in that file. The mathematical declarations are unchanged. See [the Apache 2.0 licence](../third_party/LICENSE-TauCeti). Both source subsets originally targeted Lean 4.37.0. Here they build from source on 4.37.1.

Lake fetches [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) on its original terms. The manifest records all Mathlib dependency revisions.

## Adapted arguments

The projection and measure-preservation calculations in [BVProjection.lean](Gap/BVProjection.lean) adapt [TauCeti’s reduced boundary slicing proof](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/BoundedVariation/Slicing/ReducedBoundary.lean). The adapted argument transports weighted fiber sums to the frontier. Copyright (c) 2026 The Tau Ceti contributors. The [Apache License 2.0](../third_party/LICENSE-TauCeti) applies to this material.

The integral identities in [CubeDir.lean](Gap/CubeDir.lean) and the Parseval argument in [CubeNeu.lean](Gap/CubeNeu.lean) adapt [the cube bracketing proofs](https://github.com/google-deepmind/formal-papers/blob/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Analysis/Spectral/DirichletMaxMin/WeylBracketing.lean) to the smooth Dirichlet tests and the weak Neumann trials used here. Copyright (c) 2026 The PaperLib contributors. The [Apache License 2.0](../third_party/LICENSE-PaperLib) applies to that material. The adaptations are identified in the respective files.
