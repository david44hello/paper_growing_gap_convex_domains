-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis

/-!
# The volume lower bound from plane waves (Section 5)

Version 1.0. Integrate the spectral projection estimate using the physical frequency ball.
The Fourier integral uses angular frequency, whereas Mathlib uses cycles per unit length.

For a measurable domain of finite volume, use `neumann_lower_of_coeff` with orthonormal
modes and `ProjectionEstimate`, or `neumann_lower_of_form` with the subspace and the
pointwise spectral bound on the shifted form. For the Neumann application the projection has rank
at most the given finite upper bound on the Neumann count.
No spectral construction of the Laplacian is needed for the integration argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform Real
open scoped SchwartzMap ContDiff

namespace Gap
namespace Waves

section Plancherel

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- On L¹ ∩ L² the ordinary Fourier integral represents the L² transform.
Test against compactly supported smooth functions, using Fubini on the L¹ side
and compatibility with tempered distributions on the L² side. -/
theorem fourierIntegral_ae (f : Lp ℂ 2 (volume : Measure X))
    (hf : Integrable (fun x => f x)) :
    𝓕 (fun x => f x) =ᵐ[volume] (fun ξ => 𝓕 f ξ) := by
  have hc : Continuous (𝓕 (fun x => f x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq (hc.locallyIntegrable)
    ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
  intro g hg hg'
  have hK : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  have hD : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hK.toSchwartzMap hD
  calc
    _ = ∫ x, φ x • 𝓕 (fun y => f y) x := by simp [φ]
    _ = ∫ x, 𝓕 φ x • f x := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ X) Real.continuous_fourierChar continuous_inner φ.integrable hf).symm
    _ = 𝓕 (Lp.toTemperedDistribution f) φ := by
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    _ = Lp.toTemperedDistribution (𝓕 f) φ := by
      rw [Lp.fourier_toTemperedDistribution_eq]
    _ = _ := by simp [φ]

private theorem integral_sq_norm (f : Lp ℂ 2 (volume : Measure X)) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact RCLike.ofReal_injective h.symm

/-- Plancherel for a pointwise integral transform, in Mathlib's normalization. -/
theorem fourierIntegral_sq {f : X → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧
    (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ‖h₂.toLp f‖ ^ 2 := by
  let u := h₂.toLp f
  have hu : (fun x => u x) =ᵐ[volume] f := h₂.coeFn_toLp
  have he : (fun ξ => ‖𝓕 u ξ‖ ^ 2) =ᵐ[volume] (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by
    filter_upwards [fourierIntegral_ae u (h₁.congr hu.symm)] with ξ hξ
    rw [← hξ, Real.fourier_congr_ae hu ξ]
  have h := Lp.memLp (𝓕 u)
  refine ⟨((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sq_norm, Lp.norm_fourier_eq]

end Plancherel

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d n : ℕ} {U : Set (E d)}

/-- The modes are defined on the domain, with its unnormalized volume measure. -/
abbrev Mode (U : Set (E d)) := Lp ℂ 2 (volume.restrict U)

/-- Coefficient with the plane wave in the conjugate-linear slot of the inner product.
Its modulus equals that of the coefficient with the mode in that slot. -/
def coeff (u : Mode U) (p : E d) : ℂ :=
  ∫ x in U, Complex.exp ((↑(-inner ℝ x p) : ℂ) * Complex.I) * u x

/-- Convert angular frequency to the Mathlib Fourier convention after extension by zero. -/
theorem coeff_eq_fourier (hU : MeasurableSet U) (u : Mode U) (p : E d) :
    coeff u p = 𝓕 (U.indicator (fun x => u x)) ((2 * π)⁻¹ • p) := by
  rw [coeff, ← integral_indicator hU, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · have h : -2 * π * inner ℝ x ((2 * π)⁻¹ • p) = -inner ℝ x p := by
      rw [real_inner_smul_right]
      field_simp
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h, smul_eq_mul]
  · simp [hx]

/-- Full-space Plancherel for a single mode. Finiteness of the domain gives L¹
integrability, so no integrability or Fourier bounds on the mode are inputs. -/
theorem coeff_energy (hU : MeasurableSet U) (hV : volume U < ⊤) (u : Mode U) :
    Integrable (fun p => ‖coeff u p‖ ^ 2) ∧
    (∫ p, ‖coeff u p‖ ^ 2) = (2 * π) ^ d * ‖u‖ ^ 2 := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hV.ne
  let f := U.indicator (fun x => u x)
  have h₁ : Integrable f := (integrable_indicator_iff hU).mpr
    ((Lp.memLp u).integrable (by norm_num))
  have h₂ : MemLp f 2 := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp u)
  have hnorm : ‖h₂.toLp f‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet, Lp.norm_def]
  obtain ⟨hi, he⟩ := fourierIntegral_sq h₁ h₂
  simp_rw [coeff_eq_fourier hU]
  refine ⟨hi.comp_smul (by positivity), ?_⟩
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun ξ => ‖𝓕 f ξ‖ ^ 2)
      (show 0 ≤ 2 * π by positivity), he, hnorm, smul_eq_mul, finrank_euclideanSpace_fin]

/-- The exact constant in the wave argument. -/
def neumannConstant (d : ℕ) : ℝ :=
  (∫ p in Metric.ball (0 : E d) 1, (1 - ‖p‖ ^ 2)) / (2 * π) ^ d

private theorem weight_integrable (d : ℕ) :
    IntegrableOn (fun p : E d => 1 - ‖p‖ ^ 2) (Metric.ball 0 1) := by
  have hc : Continuous (fun p : E d => 1 - ‖p‖ ^ 2) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

theorem neumannConstant_pos (d : ℕ) : 0 < neumannConstant d := by
  apply div_pos _ (by positivity)
  have hp : ∀ p ∈ Metric.ball (0 : E d) 1, 0 < 1 - ‖p‖ ^ 2 := by
    intro p h
    rw [Metric.mem_ball, dist_zero_right] at h
    nlinarith [norm_nonneg p]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      (fun p => 1 - ‖p‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with p h using (hp p h).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg (weight_integrable d)]
  exact (Metric.measure_ball_pos volume (0 : E d) zero_lt_one).trans_le
    (measure_mono fun p h => ⟨(hp p h).ne', h⟩)

private theorem radial_weight_integral (k : ℕ) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ k •
      (Set.Iio 1).indicator (fun t : ℝ => 1 - t ^ 2) r) =
        1 / (k + 1 : ℝ) - 1 / (k + 3 : ℝ) := by
  simp_rw [smul_eq_mul, ← Set.indicator_mul_right (Set.Iio (1 : ℝ)) (fun r => r ^ k)
    (fun t => 1 - t ^ 2)]
  rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [mul_sub, mul_one, ← pow_add]
  have hc (j : ℕ) : Continuous (fun r : ℝ => r ^ j) := by fun_prop
  rw [intervalIntegral.integral_sub
    ((hc k).intervalIntegrable _ _)
    ((hc (k + 2)).intervalIntegrable _ _),
    integral_pow, integral_pow]
  simp [show (k : ℝ) + 2 + 1 = k + 3 by ring]

/-- Closed form in terms of the volume of the unit ball. -/
theorem neumannConstant_eq (d : ℕ) :
    neumannConstant d =
      2 * volume.real (Metric.ball (0 : E d) 1) / ((d + 2 : ℝ) * (2 * π) ^ d) := by
  unfold neumannConstant
  cases d with
  | zero =>
    have h : (fun p : E 0 => 1 - ‖p‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext p
      simp [Subsingleton.elim p (0 : E 0)]
    rw [h, setIntegral_const, smul_eq_mul]
    norm_num
  | succ k =>
    have h : (∫ p in Metric.ball (0 : E (k + 1)) 1, (1 - ‖p‖ ^ 2)) =
        ∫ p : E (k + 1), (Set.Iio 1).indicator (fun r : ℝ => 1 - r ^ 2) ‖p‖ := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with p
      simp [Set.indicator]
    rw [h, integral_fun_norm_addHaar volume
      ((Set.Iio 1).indicator (fun r : ℝ => 1 - r ^ 2)), finrank_euclideanSpace_fin,
      Nat.add_sub_cancel, radial_weight_integral, nsmul_eq_mul, smul_eq_mul]
    push_cast
    rw [show (k : ℝ) + 1 + 2 = k + 3 by ring]
    field_simp
    ring

/-- A pointwise lower bound on the sum of squared coefficients in the open unit ball.
For an orthonormal family this sum is the squared projection norm. -/
def ProjectionEstimate (u : Fin n → Mode U) : Prop :=
  ∀ p ∈ Metric.ball (0 : E d) 1,
    (1 - ‖p‖ ^ 2) * volume.real U ≤ ∑ i, ‖coeff (u i) p‖ ^ 2

/-- Integrate the pointwise spectral estimate. The mode energy is computed
on the whole frequency space, so restricting to the unit ball only lowers it. -/
theorem neumann_lower_of_coeff (hU : MeasurableSet U) (hV : volume U < ⊤)
    (u : Fin n → Mode U) (hu : Orthonormal ℂ u) (hproj : ProjectionEstimate u) :
    neumannConstant d * volume.real U ≤ (n : ℝ) := by
  let g (i : Fin n) (p : E d) := ‖coeff (u i) p‖ ^ 2
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (g i) :=
    (coeff_energy hU hV (u i)).1
  have hs := integrable_finsetSum Finset.univ hi
  rw [neumannConstant, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    ← integral_mul_const]
  calc
    _ ≤ ∫ p in Metric.ball (0 : E d) 1, ∑ i, g i p :=
      setIntegral_mono_on ((weight_integrable d).mul_const _) hs.integrableOn
        measurableSet_ball hproj
    _ ≤ ∫ p, ∑ i, g i p := setIntegral_le_integral hs
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ _i : Fin n, (2 * π) ^ d := by
      rw [integral_finsetSum _ hi]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (∫ p, g i p) = _ from (coeff_energy hU hV (u i)).2,
        hu.norm_eq_one i, one_pow, mul_one]
    _ = _ := by simp

/-- A choice of positive constant uniform in the domain, rank and modes. -/
theorem exists_neumann_lower_of_coeff (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {U : Set (E d)} {n : ℕ}, MeasurableSet U → volume U < ⊤ →
      ∀ u : Fin n → Mode U, Orthonormal ℂ u → ProjectionEstimate u →
        c * volume.real U ≤ (n : ℝ) :=
  ⟨neumannConstant d, neumannConstant_pos d, fun hU hV => neumann_lower_of_coeff hU hV⟩

/-- A physical plane wave on the ambient Euclidean space. -/
def wave (p x : E d) : ℂ := Complex.exp ((inner ℝ x p : ℂ) * Complex.I)

@[simp] theorem norm_wave (p x : E d) : ‖wave p x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Real Fréchet differentiation of the complex exponential in the spatial variable. -/
theorem hasFDerivAt_wave (p x : E d) :
    HasFDerivAt (wave p)
      (wave p x • (Complex.I • (Complex.ofRealCLM.comp ((innerSL ℝ).flip p)))) x :=
  ((Complex.ofRealCLM.comp ((innerSL ℝ).flip p)).hasFDerivAt.mul_const Complex.I).cexp

theorem fderiv_wave_apply (p x v : E d) :
    fderiv ℝ (wave p) x v = wave p x * (Complex.I * (inner ℝ v p : ℂ)) := by
  rw [(hasFDerivAt_wave p x).fderiv]
  rfl

/-- Sum the squared norms of the coordinate derivatives, as in the Dirichlet energy. -/
theorem wave_grad_sq (p x : E d) :
    (∑ j : Fin d, ‖fderiv ℝ (wave p) x (EuclideanSpace.single j 1)‖ ^ 2) = ‖p‖ ^ 2 := by
  simp [fderiv_wave_apply, EuclideanSpace.inner_single_left, EuclideanSpace.norm_sq_eq]

/-- The shifted form at energy one on a smooth function on the ambient space.
Only its values on plane waves are used below. -/
def form (U : Set (E d)) (f : E d → ℂ) : ℝ :=
  ∫ x in U, (‖f x‖ ^ 2 -
    ∑ j : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ^ 2)

theorem form_wave (U : Set (E d)) (p : E d) :
    form U (wave p) = (1 - ‖p‖ ^ 2) * volume.real U := by
  simp_rw [form, wave_grad_sq, norm_wave, one_pow, setIntegral_const, smul_eq_mul, mul_comm]

theorem wave_memLp (hV : volume U < ⊤) (p : E d) :
    MemLp (wave p) 2 (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hV.ne
  have hc : Continuous (wave p) := by unfold wave; fun_prop
  exact MemLp.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_wave p x).le)

/-- Each directional derivative of the wave belongs to L² on the domain. -/
theorem fderiv_wave_memLp (hV : volume U < ⊤) (p v : E d) :
    MemLp (fun x => fderiv ℝ (wave p) x v) 2 (volume.restrict U) := by
  simp_rw [fderiv_wave_apply]
  exact (wave_memLp hV p).mul_const _

/-- Restrict a plane wave to the domain as an L² vector. -/
def waveL2 (hV : volume U < ⊤) (p : E d) : Mode U :=
  (wave_memLp hV p).toLp (wave p)

/-- The actual L² pairing is the Fourier integral defining the coefficient. -/
theorem inner_waveL2 (hV : volume U < ⊤) (p : E d) (u : Mode U) :
    inner ℂ (waveL2 hV p) u = coeff u p := by
  rw [L2.inner_def, coeff]
  apply integral_congr_ae
  filter_upwards [(wave_memLp hV p).coeFn_toLp] with x hx
  rw [waveL2, hx, RCLike.inner_apply']
  simp [wave, ← Complex.exp_conj]

/-- Parseval inside a finite-dimensional spectral subspace converts the projection
norm into a sum of squared moduli of ordinary Fourier integrals. -/
theorem projection_sq (hV : volume U < ⊤) (S : Submodule ℂ (Mode U))
    [FiniteDimensional ℂ S] (b : OrthonormalBasis (Fin n) ℂ S) (p : E d) :
    ‖S.orthogonalProjectionOnto (waveL2 hV p)‖ ^ 2 =
      ∑ i, ‖coeff (b i : Mode U) p‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_left]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_waveL2]

/-- Basis-free variant. Take S to be the finite-rank spectral space below one.
Only the pointwise spectral domination must be supplied for this space. -/
theorem neumann_lower (hU : MeasurableSet U) (hV : volume U < ⊤)
    (S : Submodule ℂ (Mode U)) [FiniteDimensional ℂ S]
    (hproj : ∀ p ∈ Metric.ball (0 : E d) 1,
      (1 - ‖p‖ ^ 2) * volume.real U ≤ ‖S.orthogonalProjectionOnto (waveL2 hV p)‖ ^ 2) :
    neumannConstant d * volume.real U ≤ (Module.finrank ℂ S : ℝ) := by
  let b := stdOrthonormalBasis ℂ S
  apply neumann_lower_of_coeff hU hV (fun i => (b i : Mode U))
    (b.orthonormal.comp_linearIsometry S.subtypeₗᵢ)
  intro p hp
  exact (hproj p hp).trans_eq (projection_sq hV S b p)

/-- Section 5 in terms of the original energy form. The hypothesis is the spectral
theorem's pointwise bound for the waves. The evaluation, Parseval expansion and
frequency integration are all proved here. -/
theorem neumann_lower_of_form (hU : MeasurableSet U) (hV : volume U < ⊤)
    (S : Submodule ℂ (Mode U)) [FiniteDimensional ℂ S]
    (hproj : ∀ p ∈ Metric.ball (0 : E d) 1,
      form U (wave p) ≤ ‖S.orthogonalProjectionOnto (waveL2 hV p)‖ ^ 2) :
    neumannConstant d * volume.real U ≤ (Module.finrank ℂ S : ℝ) := by
  apply neumann_lower hU hV S
  intro p hp
  rw [← form_wave]
  exact hproj p hp

end Waves
end Gap
