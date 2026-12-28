-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

-- Section 4. Testing the diagonal against a Fourier average.

/-- A bounded diagonal paired with summable signed eigenvalues gives
an absolutely convergent series bounded by the diagonal supremum
times the trace norm. -/
theorem trace_pairing_smul_bound
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {e : ι → ℝ} {b : ι → E} {M : ℝ}
    (he : Summable e) (hb : ∀ i, ‖b i‖ ≤ M) :
    Summable (fun i => e i • b i) ∧
      ‖∑' i, e i • b i‖ ≤ M * ∑' i, |e i| := by
  have hmajor : HasSum (fun i => M * |e i|) (M * ∑' i, |e i|) :=
    he.abs.hasSum.mul_left M
  have hle (i : ι) : ‖e i • b i‖ ≤ M * |e i| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  exact ⟨Summable.of_norm_bounded hmajor.summable hle,
    tsum_of_norm_bounded hmajor hle⟩

/-- The real trace pairing estimate for a signed eigenvalue sequence. -/
theorem trace_pairing_bound
    {ι : Type*} {e b : ι → ℝ} {M : ℝ}
    (he : Summable e) (hb : ∀ i, |b i| ≤ M) :
    Summable (fun i => e i * b i) ∧
      |∑' i, e i * b i| ≤ M * ∑' i, |e i| := by
  have hb' : ∀ i, ‖b i‖ ≤ M := by
    simpa only [Real.norm_eq_abs] using hb
  simpa only [smul_eq_mul, Real.norm_eq_abs] using
    trace_pairing_smul_bound he hb'

/-- The complex trace pairing estimate with real eigenvalues. -/
theorem trace_pairing_bound_complex
    {ι : Type*} {e : ι → ℝ} {b : ι → ℂ} {M : ℝ}
    (he : Summable e) (hb : ∀ i, ‖b i‖ ≤ M) :
    Summable (fun i => (e i : ℂ) * b i) ∧
      ‖∑' i, (e i : ℂ) * b i‖ ≤ M * ∑' i, |e i| := by
  simpa only [Complex.real_smul] using trace_pairing_smul_bound he hb

/-- Every diagonal entry of a bounded operator at a unit vector
is bounded in norm by its operator norm. -/
theorem norm_unit_diagonal_le_opNorm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) {v : H} (hv : ‖v‖ = 1) :
    ‖inner ℂ v (B v)‖ ≤ ‖B‖ := by
  calc
    ‖inner ℂ v (B v)‖ ≤ ‖v‖ * ‖B v‖ :=
      norm_inner_le_norm (𝕜 := ℂ) v (B v)
    _ ≤ ‖v‖ * (‖B‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg _)
    _ = ‖B‖ := by rw [hv, mul_one, one_mul]

/-- The trace pairing with the diagonal of a bounded operator
in a family of unit eigenvectors. -/
theorem trace_pairing_opNorm_bound
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ι → ℝ} {v : ι → H} (B : H →L[ℂ] H)
    (he : Summable e) (hv : ∀ i, ‖v i‖ = 1) :
    Summable (fun i => (e i : ℂ) * inner ℂ (v i) (B (v i))) ∧
      ‖∑' i, (e i : ℂ) * inner ℂ (v i) (B (v i))‖ ≤
        ‖B‖ * ∑' i, |e i| :=
  trace_pairing_bound_complex
    (b := fun i => inner ℂ (v i) (B (v i))) he
    (fun i => norm_unit_diagonal_le_opNorm B (hv i))

/-- An integrable Fourier weight and a uniformly bounded measurable
diagonal give an integrable weighted diagonal with the L¹ bound. -/
theorem fourier_diagonal_bound
    {Z 𝕜 : Type*} [MeasurableSpace Z] [RCLike 𝕜]
    {μ : Measure Z} {w d : Z → 𝕜} {C : ℝ}
    (hw : Integrable w μ) (hd : AEStronglyMeasurable d μ)
    (hC : ∀ᵐ ξ ∂μ, ‖d ξ‖ ≤ C) :
    Integrable (fun ξ => w ξ * d ξ) μ ∧
      ‖∫ ξ, w ξ * d ξ ∂μ‖ ≤ (∫ ξ, ‖w ξ‖ ∂μ) * C := by
  refine ⟨hw.mul_bdd hd hC, ?_⟩
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const C) ?_
  filter_upwards [hC] with ξ hξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _)

/-- Trace pairing for an integral of unitary conjugates of `A`.
The diagonal of `U ξ` conjugating `A` is evaluated on `U ξ (v i)`.
Only measurability of these individual unitary orbits is required. -/
theorem trace_pairing_fourier_bound
    {ι H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Z] {μ : Measure Z}
    {e : ι → ℝ} {v : ι → H} {b : ι → ℂ} {w : Z → ℂ}
    (A : H →L[ℂ] H) (U : Z → H ≃ₗᵢ[ℂ] H)
    (he : Summable e) (hv : ∀ i, ‖v i‖ = 1)
    (hw : Integrable w μ)
    (hU : ∀ i, AEStronglyMeasurable (fun ξ => U ξ (v i)) μ)
    (hb : ∀ i, b i =
      ∫ ξ, w ξ * inner ℂ (U ξ (v i)) (A (U ξ (v i))) ∂μ) :
    (∀ i, Integrable
      (fun ξ => w ξ * inner ℂ (U ξ (v i)) (A (U ξ (v i)))) μ) ∧
    (∀ i, ‖b i‖ ≤ (∫ ξ, ‖w ξ‖ ∂μ) * ‖A‖) ∧
    Summable (fun i => (e i : ℂ) * b i) ∧
    ‖∑' i, (e i : ℂ) * b i‖ ≤
      ((∫ ξ, ‖w ξ‖ ∂μ) * ‖A‖) * ∑' i, |e i| := by
  have hdiag (i : ι) :
      Integrable
        (fun ξ => w ξ * inner ℂ (U ξ (v i)) (A (U ξ (v i)))) μ ∧
      ‖b i‖ ≤ (∫ ξ, ‖w ξ‖ ∂μ) * ‖A‖ := by
    have hm : AEStronglyMeasurable
        (fun ξ => inner ℂ (U ξ (v i)) (A (U ξ (v i)))) μ :=
      (hU i).inner (A.continuous.comp_aestronglyMeasurable (hU i))
    rw [hb i]
    refine fourier_diagonal_bound hw hm ?_
    refine ae_of_all _ fun ξ => ?_
    exact norm_unit_diagonal_le_opNorm A
      (((U ξ).norm_map (v i)).trans (hv i))
  have hbound (i : ι) : ‖b i‖ ≤ (∫ ξ, ‖w ξ‖ ∂μ) * ‖A‖ :=
    (hdiag i).2
  exact ⟨fun i => (hdiag i).1, hbound,
    trace_pairing_bound_complex he hbound⟩

/-- Hilbert–Schmidt Cauchy–Schwarz for the kernel pairing
`f x y * g y x`. Integrability of the squared kernel norms on
the two product spaces implies integrability of the pairing. -/
theorem hilbert_schmidt_pairing_bound
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [RCLike 𝕜] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν]
    {f : X → Y → 𝕜} {g : Y → X → 𝕜}
    (hf : AEStronglyMeasurable
      (fun p : X × Y => f p.1 p.2) (μ.prod ν))
    (hg : AEStronglyMeasurable
      (fun p : Y × X => g p.1 p.2) (ν.prod μ))
    (hf₂ : Integrable
      (fun p : X × Y => ‖f p.1 p.2‖ ^ 2) (μ.prod ν))
    (hg₂ : Integrable
      (fun p : Y × X => ‖g p.1 p.2‖ ^ 2) (ν.prod μ)) :
    Integrable (fun p : X × Y => f p.1 p.2 * g p.2 p.1) (μ.prod ν) ∧
      ‖∫ x, ∫ y, f x y * g y x ∂ν ∂μ‖ ≤
        Real.sqrt (∫ x, ∫ y, ‖f x y‖ ^ 2 ∂ν ∂μ) *
        Real.sqrt (∫ y, ∫ x, ‖g y x‖ ^ 2 ∂μ ∂ν) := by
  have hF : MemLp (fun p : X × Y => f p.1 p.2) 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hf).mpr hf₂
  have hG : MemLp (fun p : X × Y => g p.2 p.1) 2 (μ.prod ν) :=
    ((memLp_two_iff_integrable_sq_norm hg).mpr hg₂).comp_measurePreserving
      Measure.measurePreserving_swap
  have hg₂' : Integrable
      (fun p : X × Y => ‖g p.2 p.1‖ ^ 2) (μ.prod ν) :=
    hg₂.swap
  have hfg : Integrable
      (fun p : X × Y => f p.1 p.2 * g p.2 p.1) (μ.prod ν) :=
    hF.integrable_mul hG
  refine ⟨hfg, ?_⟩
  rw [← integral_prod _ hfg, ← integral_prod _ hf₂,
    ← integral_prod_symm _ hg₂']
  refine (norm_integral_le_integral_norm _).trans ?_
  have hF' : MemLp (fun p : X × Y => f p.1 p.2)
      (ENNReal.ofReal (2 : ℝ)) (μ.prod ν) := by
    simpa using hF
  have hG' : MemLp (fun p : X × Y => g p.2 p.1)
      (ENNReal.ofReal (2 : ℝ)) (μ.prod ν) := by
    simpa using hG
  simpa only [norm_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] using
    (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hF' hG')

end Gap
