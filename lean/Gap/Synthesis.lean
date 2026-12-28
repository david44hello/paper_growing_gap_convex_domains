-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.KernelForm
public import Gap.Waves

@[expose] public section

open MeasureTheory Laplacian
open scoped RealInnerProductSpace ComplexConjugate ContDiff

namespace Gap

noncomputable section

variable {d : ℕ}

/-- The negative spatial argument compensates for conjugation in the first slot.
The density lies in the complex-linear slot. -/
def synthesize (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Density μ →ₗ[ℂ] (Space d → ℂ) where
  toFun f x := inner ℂ (PlaneWave.aLp μ (-x)) f
  map_add' f g := by funext x; exact inner_add_right _ _ _
  map_smul' c f := by funext x; exact inner_smul_right _ _ _

variable {μ : Measure (Space d)} [IsFiniteMeasure μ]

theorem synthesize_apply (f : Density μ) (x : Space d) :
    synthesize μ f x = inner ℂ (PlaneWave.aLp μ (-x)) f := rfl

private theorem conj_a_neg (x p : Space d) :
    conj (PlaneWave.a (-x) p) = PlaneWave.a x p := by
  simp [PlaneWave.a, inner_neg_right, ← Complex.exp_conj]

/-- Positive angular phase, with the representative of the density used only
inside the integral. This identity needs no support restriction. -/
theorem synthesize_eq_integral (f : Density μ) (x : Space d) :
    synthesize μ f x = ∫ p, PlaneWave.a x p * f p ∂μ := by
  rw [synthesize_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [PlaneWave.coeFn_aLp μ (-x)] with p hp
  rw [RCLike.inner_apply', hp, conj_a_neg]

namespace Synthesis

/-- Mathlib's Fourier character uses cycles and a minus sign in the transform. -/
private def pairing : Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  (-2 * Real.pi)⁻¹ • innerSL ℝ

private theorem pairing_phase (p x : Space d) :
    -2 * Real.pi * pairing p x = ⟪p, x⟫ := by
  change -2 * Real.pi * ((-2 * Real.pi)⁻¹ * ⟪p, x⟫) = _
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem transform_apply (ν : Measure (Space d)) (g : Space d → ℂ) (x : Space d) :
    VectorFourier.fourierIntegral Real.fourierChar ν pairing.toLinearMap₁₂ g x =
      ∫ p, PlaneWave.a x p * g p ∂ν := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with p
  change Complex.exp ((↑(-2 * Real.pi * pairing p x) : ℂ) * Complex.I) * g p = _
  rw [pairing_phase]
  rfl

private theorem synth_transform (f : Density μ) :
    synthesize μ f =
      VectorFourier.fourierIntegral Real.fourierChar μ pairing.toLinearMap₁₂ (⇑f) := by
  funext x
  rw [transform_apply, synthesize_eq_integral]

/-- Finiteness gives L¹ by Hölder. Unit support makes every radial weight one. -/
private theorem moment (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) (n : ℕ) :
    Integrable (fun p => ‖p‖ ^ n * ‖f p‖) μ := by
  apply ((Lp.memLp f).integrable (by norm_num)).norm.congr
  filter_upwards [hμ] with p hp
  simp [hp]

private theorem multiplier (g : Space d → ℂ) (p : Space d) {n : ℕ} (m : Fin n → Space d) :
    VectorFourier.fourierPowSMulRight pairing g p n m =
      Complex.I ^ n * ((↑(∏ i, ⟪p, m i⟫) : ℂ) * g p) := by
  have hprod : ∏ i, ⟪p, m i⟫ = (-2 * Real.pi) ^ n * ∏ i, pairing p (m i) := by
    simp_rw [← pairing_phase p]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [VectorFourier.fourierPowSMulRight_apply, Complex.real_smul, smul_eq_mul, hprod,
    Complex.ofReal_mul, Complex.ofReal_pow,
    show -(2 * (Real.pi : ℂ) * Complex.I) = Complex.I * (↑(-2 * Real.pi) : ℂ) by
      push_cast; ring, mul_pow]
  ring

end Synthesis

open Synthesis

/-- All orders are available from the moment bounds for the Fourier integral. -/
theorem synth_smooth_all (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    ContDiff ℝ ∞ (synthesize μ f) := by
  rw [synth_transform]
  exact VectorFourier.contDiff_fourierIntegral pairing (N := ⊤) (fun n _ => moment hμ f n)

theorem synth_smooth (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    ContDiff ℝ 2 (synthesize μ f) :=
  (synth_smooth_all hμ f).of_le (by norm_num)

/-- Differentiate under the integral in any list of real spatial directions.
Each derivative contributes one factor of i and one frequency projection. -/
theorem synth_iteratedFDeriv (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ)
    (x : Space d) {n : ℕ} (m : Fin n → Space d) :
    iteratedFDeriv ℝ n (synthesize μ f) x m =
      ∫ p, PlaneWave.a x p * (Complex.I ^ n * ((↑(∏ i, ⟪p, m i⟫) : ℂ) * f p)) ∂μ := by
  have hm := (Lp.memLp f).aestronglyMeasurable
  have hi := VectorFourier.integrable_fourierPowSMulRight pairing (moment hμ f n) hm
  rw [synth_transform, VectorFourier.iteratedFDeriv_fourierIntegral pairing (N := ⊤)
    (fun k _ => moment hμ f k) hm (n := n) le_top,
    Real.fourierIntegral_continuousMultilinearMap_apply' hi, transform_apply]
  simp_rw [multiplier]

/-- The coordinate derivative uses the same weighted wave as the rank-one
decomposition of the kernel, with a unit complex factor. -/
theorem synth_fderiv_coord (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ)
    (x : Space d) (j : Fin d) :
    fderiv ℝ (synthesize μ f) x (EuclideanSpace.single j 1) =
      Complex.I * inner ℂ (PlaneWave.bLp μ hμ j (-x)) f := by
  have h := synth_iteratedFDeriv hμ f x (fun _ : Fin 1 => EuclideanSpace.single j 1)
  rw [iteratedFDeriv_one_apply] at h
  rw [h, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [PlaneWave.coeFn_bLp μ hμ j (-x)] with p hp
  rw [RCLike.inner_apply', hp]
  simp [EuclideanSpace.inner_single_right, PlaneWave.b, conj_a_neg]
  ring

private theorem synth_second_coord (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ)
    (x : Space d) (j : Fin d) :
    iteratedFDeriv ℝ 2 (synthesize μ f) x
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] =
        -(∫ p, (PlaneWave.a x p * f p) * (p j : ℂ) ^ 2 ∂μ) := by
  rw [synth_iteratedFDeriv hμ, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  simp [Fin.prod_univ_two, EuclideanSpace.inner_single_right, Complex.I_sq]
  ring

private theorem integrable_second_coord (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ)
    (x : Space d) (j : Fin d) :
    Integrable (fun p => (PlaneWave.a x p * f p) * (p j : ℂ) ^ 2) μ := by
  have hf : Integrable (⇑f) μ := (Lp.memLp f).integrable (by norm_num)
  have ha : Integrable (fun p => PlaneWave.a x p * f p) μ := by
    refine hf.norm.mono' ((PlaneWave.continuous_a x).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ?_
    filter_upwards with p
    simp
  refine ha.mul_bdd (c := 1) ?_ ?_
  · exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j)).pow 2
      |>.aestronglyMeasurable
  · filter_upwards [hμ] with p hp
    rw [norm_pow, Complex.norm_real]
    exact pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le p j).trans_eq hp)

/-- On unit frequencies the sum of the squared coordinate multipliers is one.
The equation holds on the whole ambient space, without any spatial domain. -/
theorem synth_helmholtz (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    Δ (synthesize μ f) + synthesize μ f = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  funext x
  simp only [Pi.add_apply, Pi.zero_apply, EuclideanSpace.basisFun_apply,
    synth_second_coord hμ, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun j _ => integrable_second_coord hμ f x j),
    synthesize_eq_integral, neg_add_eq_zero]
  apply integral_congr_ae
  filter_upwards [hμ] with p hp
  rw [← Finset.mul_sum]
  have hs : ∑ j, (p j : ℂ) ^ 2 = 1 := by
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum,
      ← EuclideanSpace.real_norm_sq_eq, hp, one_pow, Complex.ofReal_one]
  rw [hs, mul_one]

/-- Finite spatial volume is enough for the kernel identity. -/
theorem synth_form_of_finiteVolume {U : Set (Space d)} (hU : volume U ≠ ⊤)
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    quadratic U μ f = (Waves.form U (synthesize μ f) : ℂ) := by
  rw [quadratic_eq_integral_planeWave hU hμ f, Waves.form]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards with x
  have hval : ‖synthesize μ f x‖ = ‖inner ℂ f (PlaneWave.aLp μ (-x))‖ := by
    rw [synthesize_apply, norm_inner_symm]
  have hgrad (j : Fin d) :
      ‖fderiv ℝ (synthesize μ f) x (EuclideanSpace.single j 1)‖ =
        ‖inner ℂ f (PlaneWave.bLp μ hμ j (-x))‖ := by
    rw [synth_fderiv_coord hμ, norm_mul, Complex.norm_I, one_mul, norm_inner_symm]
  simp_rw [hval, hgrad]

/-- The Section 2 energy identity for a bounded spatial set. -/
theorem synth_form {U : Set (Space d)} (hU : Bornology.IsBounded U)
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    quadratic U μ f = (Waves.form U (synthesize μ f) : ℂ) :=
  synth_form_of_finiteVolume hU.measure_lt_top.ne hμ f

end

end Gap
