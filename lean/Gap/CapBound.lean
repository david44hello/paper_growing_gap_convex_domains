-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Chart
public import Gap.Rotation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open PlaneWave
open scoped ComplexConjugate
variable {d : ℕ} {U : Set (Space d)} {τ H : ℝ} {v : Space d}

theorem Charts.coeff_bound (J : Charts U v τ H) (ht : 0 < τ) (hH : 0 < H)
    (f : Density (caps v τ)) (hf : ‖f‖ = 1)
    {g F : Space d → ℂ} (hc : Continuous F)
    (heq : ∀ x, F x = ∫ p, g p * a (-x) p ∂caps v τ)
    (hm : AEStronglyMeasurable g (caps v τ)) (hle : ∀ᵐ p ∂caps v τ, ‖g p‖ ≤ ‖f p‖) :
    (∫ x in U, ‖F x‖^2) ≤ chartBound d H τ := by
  have hg := (Lp.memLp f).of_le hm hle
  have hpos : 0 ≤ chartBound d H τ := by unfold chartBound; positivity
  refine (J.estimate ht hH hg hc heq).trans (mul_le_of_le_one_right hpos ?_)
  have hi := (memLp_two_iff_integrable_sq_norm hm).mp hg
  have hi' := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have hnorm : (∫ p, ‖f p‖^2 ∂caps v τ) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ => (real_inner_self_eq_norm_sq _).symm)
  refine (integral_mono_ae hi hi' (hle.mono fun _ hp =>
    pow_le_pow_left₀ (norm_nonneg _) hp _)).trans ?_
  rw [hnorm,hf,one_pow]

private theorem square_integrable_on (hU : Domain U) {f : Space d → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x => ‖f x‖^2) U :=
  ((hf.norm.pow 2).continuousOn.integrableOn_compact hU.bounded.isCompact_closure).mono_set
    subset_closure

theorem Charts.quadratic_bound (J : Charts U v τ H) (hU : Domain U) (ht : 0 < τ)
    (hH : 0 < H) (f : Density (caps v τ)) (hf : ‖f‖ = 1) :
    |(quadratic U (caps v τ) f).re| ≤ ((d : ℝ)+1) * chartBound d H τ := by
  let μ := caps v τ
  have hμ := caps_norm v τ
  let A := fun x : Space d => inner ℂ f (aLp μ (-x))
  let B := fun j : Fin d => fun x : Space d => inner ℂ f (bLp μ hμ j (-x))
  have ha : Continuous A := continuous_inner_aLp_neg f
  have hb : ∀ j, Continuous (B j) := continuous_inner_bLp_neg hμ f
  have h₁ : (∫ x in U, ‖A x‖^2) ≤ chartBound d H τ :=
    J.coeff_bound ht hH f hf ha (g := fun p => conj (f p))
      (fun x => inner_aLp_eq_integral f (-x)) (Lp.memLp f).aestronglyMeasurable.star
      (ae_of_all _ fun x => (Complex.norm_conj _).le)
  have h₂ (j : Fin d) : (∫ x in U, ‖B j x‖^2) ≤ chartBound d H τ := by
    refine J.coeff_bound ht hH f hf (hb j) (g := fun p => conj (f p) * (p j : ℂ)) ?_ ?_ ?_
    · intro x
      unfold B
      rw [inner_bLp_eq_integral]
      simp [b, mul_assoc]
    · exact (Lp.memLp f).aestronglyMeasurable.star.mul
        ((PiLp.continuous_apply 2 _ j).ofReal.aestronglyMeasurable)
    · filter_upwards [hμ] with p hp
      rw [norm_mul, Complex.norm_conj, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le p j).trans_eq hp)
  have hi (j : Fin d) (_ : j ∈ Finset.univ) := square_integrable_on hU (hb j)
  rw [quadratic_re_eq_integral hU.bounded hμ]
  change |∫ x in U, (‖A x‖^2 - ∑ j, ‖B j x‖^2)| ≤ _
  rw [integral_sub (square_integrable_on hU ha) (integrable_finsetSum Finset.univ hi),
    integral_finsetSum Finset.univ hi]
  have h₃ : (∑ j, ∫ x in U, ‖B j x‖^2) ≤ d * chartBound d H τ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h₂ j)
  have han : 0 ≤ ∫ x in U, ‖A x‖^2 := integral_nonneg fun _ => sq_nonneg _
  have hbn : 0 ≤ ∑ j, ∫ x in U, ‖B j x‖^2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cap_estimate {d : ℕ} (C : ChartInput d) : CapEstimate d := by
  intro H τ hH ht ht'
  refine ⟨((d:ℝ)+1) * chartBound d H τ, by unfold chartBound; positivity, ?_⟩
  intro U v a hU hv hslab R i
  obtain ⟨J⟩ := C U v a H τ hU hv hH ht ht' hslab
  have h := J.quadratic_bound hU ht hH (R.basis i) (R.basis.orthonormal.1 i)
  rwa [R.form_basis, Complex.ofReal_re] at h

end Gap
