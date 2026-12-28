-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

/-!
# The overlap estimate in §5

We use the real inner product on ℂ, the real part of its Hermitian product.
All support conditions hold up to null sets, as appropriate for zero extensions.
The heat bound and the translation estimate are separate inputs. We use
orthonormality only to deduce that each mode has L² norm one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise

namespace Gap

section Correlation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {f g : X → ℂ}

private theorem real_inner_polarization (v w : ℂ) :
    ⟪v, w⟫_ℝ = (‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]
  ring

private theorem integrable_mode_correlation (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  simp_rw [real_inner_polarization]
  exact ((hf.norm.integrable_sq.add hg.norm.integrable_sq).sub
    (hf.sub hg).norm.integrable_sq).div_const 2

/-- Two unit modes at squared L² distance at most one have real correlation
at least one half. Membership in L² ensures all three integrals exist. -/
theorem half_le_mode_correlation (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf_unit : (∫ x, ‖f x‖ ^ 2 ∂μ) = 1) (hg_unit : (∫ x, ‖g x‖ ^ 2 ∂μ) = 1)
    (hdist : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ 1) :
    1 / 2 ≤ ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
  have hi : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have hsum : Integrable (fun x => ‖f x‖ ^ 2 + ‖g x‖ ^ 2) μ :=
    hf.norm.integrable_sq.add hg.norm.integrable_sq
  simp_rw [real_inner_polarization]
  rw [integral_div, integral_sub hsum hi,
    integral_add hf.norm.integrable_sq hg.norm.integrable_sq, hf_unit, hg_unit]
  linarith

/-- Integrating the squared pointwise norm gives the square of the real L² norm. -/
theorem integral_norm_sq_eq_lpNorm_sq (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = lpNorm f 2 μ ^ 2 := by
  rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

variable {a : ℕ} {M : ℝ} {S T : Set X} {u v : Fin a → X → ℂ}

/-- For two families supported in measurable sets, a common bound on their
densities controls their summed real correlation by the measure of the overlap.
Only the intersection must have finite measure. -/
theorem sum_correlation_le_overlap
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hfin : μ (S ∩ T) ≠ ∞)
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (huS : ∀ i, ∀ᵐ x ∂μ, x ∉ S → u i x = 0)
    (hvT : ∀ i, ∀ᵐ x ∂μ, x ∉ T → v i x = 0)
    (hdu : ∀ᵐ x ∂μ, ∑ i, ‖u i x‖ ^ 2 ≤ M)
    (hdv : ∀ᵐ x ∂μ, ∑ i, ‖v i x‖ ^ 2 ≤ M) :
    (∑ i, ∫ x, ⟪u i x, v i x⟫_ℝ ∂μ) ≤ M * μ.real (S ∩ T) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => ⟪u i x, v i x⟫_ℝ) μ :=
    fun i _ => integrable_mode_correlation (hu i) (hv i)
  rw [← integral_finsetSum Finset.univ hi]
  calc
    _ ≤ ∫ x, (S ∩ T).indicator (fun _ => M) x ∂μ := by
      apply integral_mono_ae (integrable_finsetSum Finset.univ hi)
        ((integrable_indicator_iff (hS.inter hT)).2 (integrableOn_const hfin))
      filter_upwards [ae_all_iff.mpr huS, ae_all_iff.mpr hvT, hdu, hdv] with x hx hy h₁ h₂
      by_cases h : x ∈ S ∩ T
      · rw [Set.indicator_of_mem h]
        -- Sum the inequality 2 Re ⟨v,w⟩ ≤ ‖v‖² + ‖w‖² over the modes.
        have hsum : 2 * (∑ i, ⟪u i x, v i x⟫_ℝ) ≤
            (∑ i, ‖u i x‖ ^ 2) + ∑ i, ‖v i x‖ ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [real_inner_polarization]
          linarith [sq_nonneg ‖u i x - v i x‖]
        linarith
      · rw [Set.indicator_of_notMem h]
        apply le_of_eq
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hxS : x ∈ S
        · rw [hy i (fun hxT => h ⟨hxS, hxT⟩), inner_zero_right]
        · rw [hx i hxS, inner_zero_left]
    _ = M * μ.real (S ∩ T) := by
      rw [integral_indicator_const M (hS.inter hT), smul_eq_mul, mul_comm]

end Correlation

section Translations

variable {d a : ℕ} {M : ℝ}
variable {U : Set (EuclideanSpace ℝ (Fin d))}
variable {u : Fin a → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The integral version for a single displacement. The second support is
the preimage under subtraction by `z`, i.e. the translate of `U` by `z`.
This version also works for large shifts if the given distance bound holds. -/
theorem overlap_of_sq_integral
    (hU : MeasurableSet U) (hfin : volume U ≠ ∞)
    (hu : ∀ i, MemLp (u i) 2 volume)
    (hsupp : ∀ i, ∀ᵐ x ∂volume, x ∉ U → u i x = 0)
    (hunit : ∀ i, (∫ x, ‖u i x‖ ^ 2) = 1)
    (hdensity : ∀ᵐ x ∂volume, ∑ i, ‖u i x‖ ^ 2 ≤ M)
    (z : EuclideanSpace ℝ (Fin d)) (hshift : ∀ i, (∫ x, ‖u i x - u i (x - z)‖ ^ 2) ≤ 1) :
    (a : ℝ) ≤ 2 * M * volume.real (U ∩ ((· - z) ⁻¹' U)) := by
  have hp := measurePreserving_sub_right volume z
  let v : Fin a → EuclideanSpace ℝ (Fin d) → ℂ := fun i x => u i (x - z)
  have hv : ∀ i, MemLp (v i) 2 volume := fun i => (hu i).comp_measurePreserving hp
  have hcorr : ∀ i, 1 / 2 ≤ ∫ x, ⟪u i x, v i x⟫_ℝ := by
    intro i
    refine half_le_mode_correlation (hu i) (hv i) (hunit i) ?_ (hshift i)
    exact (integral_sub_right_eq_self (μ := volume) (fun x => ‖u i x‖ ^ 2) z).trans (hunit i)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcorr i)
  -- Translation preserves null sets, so both a.e. bounds transfer to the same shift.
  have hh := sum_correlation_le_overlap (u := u) (v := v) (μ := volume) (M := M)
    hU (hU.preimage hp.measurable)
    (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left))
    hu hv hsupp (fun i => hp.quasiMeasurePreserving.ae (hsupp i))
    hdensity (hp.quasiMeasurePreserving.ae hdensity)
  have h := hl.trans hh
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- The §5 overlap bound with the unit norm, heat density and translation
estimates given explicitly. The shift hypothesis is per mode on the unit ball. -/
theorem overlap_of_unit_modes
    (hU : MeasurableSet U) (hfin : volume U ≠ ∞)
    (hu : ∀ i, MemLp (u i) 2 volume)
    (hsupp : ∀ i, ∀ᵐ x ∂volume, x ∉ U → u i x = 0)
    (hunit : ∀ i, lpNorm (u i) 2 volume = 1)
    (hdensity : ∀ᵐ x ∂volume, ∑ i, ‖u i x‖ ^ 2 ≤ M)
    (hshift : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ 1 → ∀ i,
      lpNorm (fun x => u i x - u i (x - z)) 2 volume ≤ 1)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ 1) :
    (a : ℝ) ≤ 2 * M * volume.real (U ∩ (z +ᵥ U)) := by
  have htrans : z +ᵥ U = (· - z) ⁻¹' U := by
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_preimage,
      sub_eq_add_neg, add_comm]
  rw [htrans]
  refine overlap_of_sq_integral hU hfin hu hsupp ?_ hdensity z ?_
  · intro i
    rw [integral_norm_sq_eq_lpNorm_sq (hu i), hunit i, one_pow]
  · intro i
    have hi : MemLp (fun x => u i x - u i (x - z)) 2 volume :=
      (hu i).sub ((hu i).comp_measurePreserving (measurePreserving_sub_right volume z))
    rw [integral_norm_sq_eq_lpNorm_sq hi]
    exact pow_le_one₀ lpNorm_nonneg (hshift z hz i)

/-- The orthonormal-family form of §5. Orthonormality is imposed in complex
L², while the support and heat bounds refer to the chosen representatives. -/
theorem overlap_of_orthonormal
    (hU : MeasurableSet U) (hfin : volume U ≠ ∞)
    (hu : ∀ i, MemLp (u i) 2 volume)
    (hsupp : ∀ i, ∀ᵐ x ∂volume, x ∉ U → u i x = 0)
    (horth : Orthonormal ℂ (fun i => (hu i).toLp (u i)))
    (hdensity : ∀ᵐ x ∂volume, ∑ i, ‖u i x‖ ^ 2 ≤ M)
    (hshift : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ 1 → ∀ i,
      lpNorm (fun x => u i x - u i (x - z)) 2 volume ≤ 1)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ 1) :
    (a : ℝ) ≤ 2 * M * volume.real (U ∩ (z +ᵥ U)) := by
  refine overlap_of_unit_modes hU hfin hu hsupp ?_ hdensity hshift z hz
  intro i
  rw [← toReal_eLpNorm, ← Lp.norm_toLp (u i) (hu i)]
  exact horth.norm_eq_one i

end Translations

end Gap
