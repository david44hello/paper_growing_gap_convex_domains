-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace Gap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sphere_identity {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    1 - ⟪p,q⟫ = ‖q-p‖^2 / 2 := by
  have h := norm_sub_sq_real q p
  rw [hp, hq] at h
  nlinarith [real_inner_comm p q]

theorem boundary_identity {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    {F B : ℂ} (hgg : B = Complex.I * (‖q-p‖:ℂ)^2 * F) :
    ((1 - ⟪p,q⟫ : ℝ) : ℂ)*F = B / (2 * Complex.I) := by
  apply (eq_div_iff
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)).2
  rw [hgg, sphere_identity hp hq]
  push_cast
  ring

theorem pair_factor {p q n : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ((⟪q-p,n⟫ : ℝ) : ℂ) / (2 * Complex.I) * ((1 - ⟪q,p⟫ : ℝ) : ℂ) =
      (⟪q-p,n⟫ : ℂ) * (‖q-p‖:ℂ)^2 / (4 * Complex.I) := by
  rw [← real_inner_comm q p, sphere_identity hp hq]
  push_cast
  field_simp [Complex.I_ne_zero]
  ring

end Gap
