-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions
public import Gap.CapGeometry

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

/-- Uniform decay for a family of scalar amplitudes on a pair of spheres.
Two extra unit parameters can take directional derivatives and components. -/
def DoubleBound (d : ℕ) : Prop :=
  ∀ a : (Space d × Space d × Space d) × (Space d × Space d) → ℝ, ContDiff ℝ ∞ a →
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n u w : Space d, ‖n‖ = 1 → ‖u‖ = 1 → ‖w‖ = 1 →
    (∀ v p q : Space d, ‖v‖ = 1 → ‖p‖ = 1 → ‖q‖ = 1 →
      (p,q) ∈ tsupport (fun t => a ((n,u,w),t)) →
      (1:ℝ)/2 ≤ ‖v - ⟪v,p⟫ • p‖^2 + ‖v - ⟪v,q⟫ • q‖^2) →
    ∀ z : Space d, ‖∫ p, ∫ q, (a ((n,u,w),(p,q)) : ℂ) *
      Complex.exp ((⟪q-p,z⟫:ℂ)*Complex.I) ∂surface d ∂surface d‖ ≤ C/(1+‖z‖)^m

end Gap
