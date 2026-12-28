-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

open Metric

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The integral of an integrable majorant outside growing balls tends to zero. -/
theorem pairing_ball_tail {g : E → ℝ} (hg : Integrable g volume) :
    Tendsto (fun R : ℝ => ∫ z in (ball (0 : E) R)ᶜ, g z)
      atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := g)
    (s := fun R : ℝ => (ball (0 : E) R)ᶜ)
    (fun _ => measurableSet_ball.compl)
    (fun _ _ hRS => compl_subset_compl.2 (ball_subset_ball hRS))
    ⟨0, hg.integrableOn⟩
  have hempty : (⋂ R : ℝ, (ball (0 : E) R)ᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have hz' : z ∉ ball (0 : E) (dist z 0 + 1) :=
      mem_iInter.1 hz (dist z 0 + 1)
    exact hz' (mem_ball.2 (lt_add_one _))
  rw [hempty, setIntegral_empty] at h
  exact h

/-- Local L¹ convergence of bounded indicators implies convergence of their
pairings with a bounded kernel admitting an integrable majorant. -/
theorem tendsto_kernel_pairing_of_local_L1
    {L g : E → ℝ} {a : ℝ → E → ℝ} {a₀ : E → ℝ} {B : ℝ}
    (hg : Integrable g volume)
    (hL : ∀ z, |L z| ≤ g z)
    (hB : ∀ z, |L z| ≤ B)
    (ha : ∀ r z, a r z ∈ Icc (0 : ℝ) 1)
    (ha₀ : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1)
    (hint : ∀ r, Integrable (fun z => L z * a r z) volume)
    (hint₀ : Integrable (fun z => L z * a₀ z) volume)
    (hballInt : ∀ r R : ℝ, 0 < R →
      IntegrableOn (fun z => |a r z - a₀ z|) (ball (0 : E) R) volume)
    (hlocal : ∀ R : ℝ, 0 < R →
      Tendsto (fun r : ℝ => ∫ z in ball (0 : E) R, |a r z - a₀ z|)
        atTop (𝓝 0)) :
    Tendsto (fun r : ℝ => ∫ z, L z * a r z) atTop
      (𝓝 (∫ z, L z * a₀ z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have htail : ∀ᶠ R : ℝ in atTop,
      (∫ z in (ball (0 : E) R)ᶜ, g z) < ε / 2 :=
    (pairing_ball_tail hg).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨R, hR, hRtail⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and htail).exists
  have hnear := (hlocal R hR).const_mul B
  rw [mul_zero] at hnear
  have hsmall : ∀ᶠ r : ℝ in atTop,
      B * (∫ z in ball (0 : E) R, |a r z - a₀ z|) < ε / 2 :=
    hnear.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall] with r hr
  let f : E → ℝ := fun z => L z * a r z - L z * a₀ z
  have hf : Integrable f volume := (hint r).sub hint₀
  have hnorm (z : E) : ‖f z‖ = |L z| * |a r z - a₀ z| := by
    dsimp only [f]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  have hin : ‖∫ z in ball (0 : E) R, f z‖ ≤
      B * (∫ z in ball (0 : E) R, |a r z - a₀ z|) := by
    have hd : Integrable (fun z => |a r z - a₀ z|)
        (volume.restrict (ball (0 : E) R)) :=
      hballInt r R hR
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hd.const_mul B)
      (.of_forall fun z => ?_)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)
  have hout : ‖∫ z in (ball (0 : E) R)ᶜ, f z‖ ≤
      ∫ z in (ball (0 : E) R)ᶜ, g z := by
    have hgt : Integrable g (volume.restrict (ball (0 : E) R)ᶜ) :=
      hg.integrableOn
    refine norm_integral_le_of_norm_le hgt (.of_forall fun z => ?_)
    have hd : |a r z - a₀ z| ≤ 1 := by
      exact abs_sub_le_iff.2
        ⟨(sub_le_self _ (ha₀ z).1).trans (ha r z).2,
         (sub_le_self _ (ha r z).1).trans (ha₀ z).2⟩
    rw [hnorm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (hL z)
  have hmeas : MeasurableSet (ball (0 : E) R) := measurableSet_ball
  rw [dist_eq_norm, ← integral_sub (hint r) hint₀]
  change ‖∫ z, f z‖ < ε
  rw [← integral_add_compl hmeas hf]
  calc
    _ ≤ ‖∫ z in ball (0 : E) R, f z‖ +
        ‖∫ z in (ball (0 : E) R)ᶜ, f z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (hin.trans_lt hr) (hout.trans_lt hRtail)
    _ = ε := add_halves ε

/-- The integrated boundary pairing limit of §7.

Here `μ` is the boundary measure restricted to the retained set `S`,
`a r x z` represents the indicator of the rescaled domain at `x - z / r`,
and `a₀ x z` represents the tangent half-space indicator. The proof only
uses their values in `[0,1]` and the assumed local L¹ convergence. -/
theorem tendsto_boundary_pairing
    {μ : Measure E} [IsFiniteMeasure μ]
    {L : E → E → ℝ} {g : E → ℝ}
    {a : ℝ → E → E → ℝ} {a₀ : E → E → ℝ}
    {B c : ℝ}
    (hg : Integrable g volume)
    (hL : ∀ x z, |L x z| ≤ g z)
    (hB : ∀ x z, |L x z| ≤ B)
    (ha : ∀ r x z, a r x z ∈ Icc (0 : ℝ) 1)
    (ha₀ : ∀ x z, a₀ x z ∈ Icc (0 : ℝ) 1)
    (hint : ∀ r x, Integrable (fun z => L x z * a r x z) volume)
    (hint₀ : ∀ x, Integrable (fun z => L x z * a₀ x z) volume)
    (hballInt : ∀ (r : ℝ) (x : E) (R : ℝ), 0 < R →
      IntegrableOn (fun z => |a r x z - a₀ x z|) (ball (0 : E) R) volume)
    (hmeas : ∀ r : ℝ,
      AEStronglyMeasurable (fun x => ∫ z, L x z * a r x z) μ)
    (hlocal : ∀ᵐ x ∂μ, ∀ R : ℝ, 0 < R →
      Tendsto (fun r : ℝ => ∫ z in ball (0 : E) R, |a r x z - a₀ x z|)
        atTop (𝓝 0))
    (hhalf : ∀ᵐ x ∂μ, (∫ z, L x z * a₀ x z) = c) :
    Tendsto (fun r : ℝ => ∫ x, (∫ z, L x z * a r x z) ∂μ)
      atTop (𝓝 (c * μ.real univ)) := by
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun r : ℝ => ∫ z, L x z * a r x z) atTop (𝓝 c) := by
    filter_upwards [hlocal, hhalf] with x hx hcx
    rw [← hcx]
    exact tendsto_kernel_pairing_of_local_L1
      (L := L x) (a := fun r => a r x) (a₀ := a₀ x)
      hg (hL x) (hB x) (fun r => ha r x) (ha₀ x)
      (fun r => hint r x) (hint₀ x) (fun r => hballInt r x) hx
  have hdom (r : ℝ) : ∀ᵐ x ∂μ,
      ‖∫ z, L x z * a r x z‖ ≤ ∫ z, g z := by
    refine .of_forall fun x => ?_
    refine norm_integral_le_of_norm_le hg (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha r x z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ha r x z).2).trans
      (hL x z)
  have hc : (∫ _x : E, c ∂μ) = c * μ.real univ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [← hc]
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _ : E => ∫ z, g z)
    (.of_forall hmeas) (.of_forall hdom) (integrable_const _) hpoint

end Gap
