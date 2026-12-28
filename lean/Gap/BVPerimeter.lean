-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.Distribution.TestFunction.Divergence

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Distributions

namespace Gap

variable {d : ℕ} {U : Set (Space d)}

private theorem divergence_coord (φ : 𝓓(⊤, Space d)) (x : Space d) :
    TestFunction.divergenceCLM φ x =
      ∑ i : Fin d, fderiv ℝ (φ : Space d → Space d) x (EuclideanSpace.single i 1) i := by
  rw [TestFunction.divergenceCLM_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [EuclideanSpace.inner_single_left]

/-- The variational perimeter in the statement equals total variation on the
whole ambient space. The identity holds also when either supremum is infinite. -/
theorem variation_eq_perimeter (hU : MeasurableSet U) :
    variation U = TauCeti.perimeter volume ⊤ U := by
  rw [variation, TauCeti.perimeter_eq_iSup hU.nullMeasurableSet]
  simp_rw [divergence_coord]
  apply le_antisymm
  · refine iSup₂_le fun F hF => ?_
    let φ : 𝓓(⊤, Space d) := ⟨F, hF.1, hF.2.1, subset_univ _⟩
    exact le_iSup₂_of_le φ hF.2.2 le_rfl
  · refine iSup₂_le fun φ hφ => ?_
    exact le_iSup₂_of_le (φ : Space d → Space d)
      ⟨φ.contDiff, φ.hasCompactSupport, hφ⟩ le_rfl

end Gap
