-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.GraphForms
public import Gap.GraphDir
public import Gap.Theorems

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

/-- The spectral comparison needs only a trial space inside the full form
domain. No boundary extension property or compactness of the Neumann
resolvent is required. -/
theorem forms_exist {d : ℕ} (hd : 2 ≤ d) : FormInput d := by
  intro U n hU hn
  obtain ⟨u,ho,he,hc⟩ := Graph.graph_dirichlet hd hU
  exact Graph.spectrum_of_core hd hU hn.1 u ho he hc

/-- Theorem 1.3. In any fixed dimension at least two and for every H > 0,
a common positive constant works on all bounded nonempty open sets in
slabs of width H/k. No perimeter hypothesis. -/
theorem slab_theorem {d : ℕ} (hd : 2 ≤ d) {H : ℝ} (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → ∀ k : ℝ, 0 < k →
      Slab U (H/k) → GapBound U k (c * vol U * k^d) :=
  slab_gap hd (forms_exist hd) hH

end Gap
