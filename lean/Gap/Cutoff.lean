-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace Gap

theorem strip_factor {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (hfinite : μ s ≠ ⊤)
    (b : X → ℝ) (hb : ∀ x, b x ∈ Set.Icc (0:ℝ) 1)
    (hoff : ∀ x ∉ s, b x = 1) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    Real.sqrt (∫ x, ‖(1 - (b x:ℂ)) * f x‖^2 ∂μ) ≤ Real.sqrt (μ.real s) := by
  apply Real.sqrt_le_sqrt
  have hbound :
      ∀ x, ‖(1 - (b x : ℂ)) * f x‖ ^ 2 ≤
        s.indicator (fun _ : X => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have hb0 : 0 ≤ 1 - b x := sub_nonneg.mpr (hb x).2
      have hnorm : ‖1 - (b x : ℂ)‖ ≤ 1 := by
        have hcast : (1 - (b x : ℂ)) = ((1 - b x : ℝ) : ℂ) := by
          simp only [Complex.ofReal_sub, Complex.ofReal_one]
        rw [hcast]
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0] using
          (sub_le_self (1 : ℝ) (hb x).1)
      have hprod : ‖(1 - (b x : ℂ)) * f x‖ ≤ 1 := by
        calc
          ‖(1 - (b x : ℂ)) * f x‖ =
              ‖1 - (b x : ℂ)‖ * ‖f x‖ := norm_mul _ _
          _ ≤ 1 * 1 :=
            mul_le_mul hnorm (hf x) (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      calc
        ‖(1 - (b x : ℂ)) * f x‖ ^ 2 =
            ‖(1 - (b x : ℂ)) * f x‖ *
              ‖(1 - (b x : ℂ)) * f x‖ := pow_two _
        _ ≤ 1 * 1 :=
          mul_le_mul hprod hprod (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    · simp [hx, hoff x hx]
  by_cases hint : Integrable (fun x => ‖(1 - (b x : ℂ)) * f x‖ ^ 2) μ
  · have hind : Integrable (s.indicator (fun _ : X => (1 : ℝ))) μ := by
      apply (integrable_indicator_iff hs).2
      simp [hfinite, lt_top_iff_ne_top]
    calc
      (∫ x, ‖(1 - (b x : ℂ)) * f x‖ ^ 2 ∂μ) ≤
          ∫ x, s.indicator (fun _ : X => (1 : ℝ)) x ∂μ :=
        integral_mono_ae hint hind (Filter.Eventually.of_forall hbound)
      _ = μ.real s := by
        rw [integral_indicator hs]
        simp [Measure.real]
  · rw [integral_undef hint]
    exact ENNReal.toReal_nonneg

theorem rank_one_cut (a b u v : ℂ) :
    u*v - (a*u)*(b*v) = ((1-a)*u)*v + (a*u)*((1-b)*v) := by
  ring

end Gap
