-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Testing
public import Gap.TraceDiagonal
public import Gap.TraceSum
public import Gap.HSIdentity
public import Gap.FourierCap
public import Gap.DirScale
public import Gap.SobolevScale

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

theorem spectralScaling (d : ℕ) : SpectralScaling d :=
  ⟨fun hU hk => closed_dilate hU hk, fun hU hk hn => upper_dilate hU hk hn⟩

variable {d : ℕ} {U : Set (Space d)} {μ : Measure (Space d)}

/-- A bounded integral operator with an orthonormal eigenbasis and real eigenvalues. -/
structure Resolution (U : Set (Space d)) (μ : Measure (Space d)) where
  T : Density μ →L[ℂ] Density μ
  basis : HilbertBasis ℕ ℂ (Density μ)
  ev : ℕ → ℝ
  action : ∀ f, ∀ᵐ p ∂μ, T f p = ∫ q, kernel U p q * f q ∂μ
  eigen : ∀ i, T (basis i) = (ev i : ℂ) • basis i

namespace Resolution

variable (R : Resolution U μ)

theorem repr (f : Density μ) : inner ℂ f (R.T f) = quadratic U μ f := by
  rw [L2.inner_def, quadratic]
  apply integral_congr_ae
  filter_upwards [R.action f] with p hp
  rw [RCLike.inner_apply', hp, ← integral_const_mul]
  simp [mul_assoc]

theorem hs [IsFiniteMeasure μ] (hU : Domain U) (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) :
    (∑' i, (R.ev i)^2) = ∫ t, ‖kernel U t.1 t.2‖^2 ∂μ.prod μ := by
  have hX : Continuous (indicatorTransform U) := continuous_X hU.bounded
  have hc : Continuous (fun t : Space d × Space d => kernel U t.1 t.2) := by
    unfold kernel
    fun_prop
  exact hilbertSchmidt_identity_of_sphere_operator (kernel U) R.basis R.ev R.T hc hμ
    R.action R.eigen

theorem form_basis (i : ℕ) : quadratic U μ (R.basis i) = (R.ev i : ℂ) := by
  rw [← R.repr, R.eigen, inner_smul_right, inner_self_eq_norm_sq_to_K,
      R.basis.orthonormal.1 i]
  simp

private def synth (s : Finset ℕ) : (s → ℂ) →ₗ[ℂ] Density μ where
  toFun a := ∑ i : s, a i • R.basis i.val
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

private theorem coord (s : Finset ℕ) (a : s → ℂ) (i : s) :
    inner ℂ (R.synth s a) (R.basis i.val) = star (a i) := by
  classical
  change inner ℂ (∑ j : s, a j • R.basis j.val) _ = _
  rw [sum_inner, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, R.basis.orthonormal.1]
    simp
  · intro j _ hji
    rw [inner_smul_left, R.basis.orthonormal.2 (show j.val ≠ i.val from
      fun he => hji (Subtype.ext he)), mul_zero]
  · simp

theorem diag : Diagonal U μ R.ev := by
  intro s _
  refine ⟨R.synth s, fun a => ?_⟩
  rw [← R.repr]
  have h : R.T (R.synth s a) = ∑ i : s, a i • ((R.ev i.val : ℂ) • R.basis i.val) := by
    simp [synth, map_sum, R.eigen]
  rw [h, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, R.coord]
  rw [show a i * ((R.ev i.val : ℂ) * star (a i)) =
      (R.ev i.val : ℂ) * (a i * star (a i)) by ring]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

open PlaneWave in
/-- Parseval applied before the spatial integral. The two coefficient equations
are the integrability and Fubini parts of the plane-wave representation. -/
theorem trace_of_coefficients [IsFiniteMeasure μ] (hU : Domain U)
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (ha : ∀ i, AEStronglyMeasurable
      (fun x => inner ℂ (R.basis i) (aLp μ (-x))) (volume.restrict U))
    (hb : ∀ j i, AEStronglyMeasurable
      (fun x => inner ℂ (R.basis i) (bLp μ hμ j (-x))) (volume.restrict U))
    (hform : ∀ f : Density μ, (quadratic U μ f).re = ∫ x in U,
      (‖inner ℂ f (aLp μ (-x))‖^2 - ∑ j : Fin d, ‖inner ℂ f (bLp μ hμ j (-x))‖^2)) :
    ZeroTrace U μ R.ev := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU.bounded.measure_lt_top.ne
  have ht := trace_zero_of_pointwise_parseval (μ := volume.restrict U)
    (fun i x => inner ℂ (R.basis i) (aLp μ (-x)))
    (fun j i x => inner ℂ (R.basis i) (bLp μ hμ j (-x)))
    (μ.real univ) (fun j => ∫ p, ‖p j‖^2 ∂μ) R.ev ha hb
    (fun x => summable_a R.basis (-x)) (fun x => tsum_a R.basis (-x))
    (fun j x => summable_b hμ R.basis j (-x)) (fun j x => tsum_b hμ R.basis j (-x))
    (sum_coordinate_sq μ hμ).symm (fun i => by simpa [R.form_basis] using hform (R.basis i))
  exact ⟨R.diag, ht.1, ht.2⟩

end Resolution

end Gap
