-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise
open scoped ComplexConjugate

/-- The weighted arithmetic-geometric mean inequality for a nonnegative weight. -/
theorem weighted_am_gm {w : ℝ} (hw : 0 ≤ w) (a b : ℝ) :
    a * w * b ≤ (1 / 2 : ℝ) * (w * a ^ 2 + w * b ^ 2) := by
  apply sub_nonneg.mp
  rw [show (1 / 2 : ℝ) * (w * a ^ 2 + w * b ^ 2) - a * w * b =
      (w / 2) * (a - b) ^ 2 by ring]
  exact mul_nonneg (div_nonneg hw (by norm_num)) (sq_nonneg _)

/-- The quadratic form version of Schur's estimate, with explicit
integrability hypotheses on the three product-space integrands. -/
theorem kernel_quadratic_form_le_of_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℂ} {f : X → ℂ} {M : ℝ}
    (hf : MemLp f 2 μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, ‖K x y‖ ∂μ) ≤ M)
    (hcol : ∀ᵐ y ∂μ, (∫ x, ‖K x y‖ ∂μ) ≤ M)
    (hform : Integrable
      (fun p : X × X => conj (f p.1) * K p.1 p.2 * f p.2) (μ.prod μ))
    (hleft : Integrable
      (fun p : X × X => ‖K p.1 p.2‖ * ‖f p.1‖ ^ 2) (μ.prod μ))
    (hright : Integrable
      (fun p : X × X => ‖K p.1 p.2‖ * ‖f p.2‖ ^ 2) (μ.prod μ)) :
    ‖∫ x, ∫ y, conj (f x) * K x y * f y ∂μ ∂μ‖ ≤
      M * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have marginal (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
      (hgM : ∀ᵐ x ∂μ, g x ≤ M) :
      (∫ x, g x * ‖f x‖ ^ 2 ∂μ) ≤ M * ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hsq.const_mul M) ?_
    · exact ae_of_all μ fun x => mul_nonneg (hg x) (sq_nonneg ‖f x‖)
    · filter_upwards [hgM] with x hx
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg ‖f x‖)
  have hrow_bound :
      (∫ p : X × X, ‖K p.1 p.2‖ * ‖f p.1‖ ^ 2 ∂μ.prod μ) ≤
        M * ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [integral_prod _ hleft]
    simp only [integral_mul_const]
    exact marginal (fun x => ∫ y, ‖K x y‖ ∂μ)
      (fun x => integral_nonneg fun y => norm_nonneg (K x y)) hrow
  have hcol_bound :
      (∫ p : X × X, ‖K p.1 p.2‖ * ‖f p.2‖ ^ 2 ∂μ.prod μ) ≤
        M * ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [integral_prod_symm _ hright]
    simp only [integral_mul_const]
    exact marginal (fun y => ∫ x, ‖K x y‖ ∂μ)
      (fun y => integral_nonneg fun x => norm_nonneg (K x y)) hcol
  rw [← integral_prod _ hform]
  calc
    _ ≤ ∫ p : X × X, ‖conj (f p.1) * K p.1 p.2 * f p.2‖ ∂μ.prod μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p : X × X, (1 / 2 : ℝ) *
          (‖K p.1 p.2‖ * ‖f p.1‖ ^ 2 +
           ‖K p.1 p.2‖ * ‖f p.2‖ ^ 2) ∂μ.prod μ := by
      refine integral_mono hform.norm
        ((hleft.add hright).const_mul (1 / 2 : ℝ)) ?_
      intro p
      change ‖conj (f p.1) * K p.1 p.2 * f p.2‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact weighted_am_gm (norm_nonneg (K p.1 p.2)) ‖f p.1‖ ‖f p.2‖
    _ ≤ M * ∫ x, ‖f x‖ ^ 2 ∂μ := by
      rw [integral_const_mul, integral_add hleft hright]
      linarith only [hrow_bound, hcol_bound]

/-- A bounded measurable complex kernel whose absolute row and column
integrals are at most `M` has quadratic form bounded by `M` times the
squared L² norm. The row and column bounds need only hold almost everywhere. -/
theorem kernel_quadratic_form_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℂ} {f : X → ℂ} {B M : ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hB : ∀ x y, ‖K x y‖ ≤ B)
    (hrow : ∀ᵐ x ∂μ, (∫ y, ‖K x y‖ ∂μ) ≤ M)
    (hcol : ∀ᵐ y ∂μ, (∫ x, ‖K x y‖ ∂μ) ≤ M)
    (hfm : Measurable f)
    (hf : MemLp f 2 μ) :
    ‖∫ x, ∫ y, conj (f x) * K x y * f y ∂μ ∂μ‖ ≤
      M * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hm₁ : Measurable (fun p : X × X => ‖f p.1‖ ^ 2) := by
    fun_prop
  have hm₂ : Measurable (fun p : X × X => ‖f p.2‖ ^ 2) := by
    fun_prop
  have hi₁ : Integrable (fun p : X × X => ‖f p.1‖ ^ 2) (μ.prod μ) := by
    rw [integrable_prod_iff' hm₁.aestronglyMeasurable]
    exact ⟨ae_of_all μ (fun _ => hsq),
      integrable_const (∫ x, ‖(‖f x‖ ^ 2)‖ ∂μ)⟩
  have hi₂ : Integrable (fun p : X × X => ‖f p.2‖ ^ 2) (μ.prod μ) := by
    rw [integrable_prod_iff hm₂.aestronglyMeasurable]
    exact ⟨ae_of_all μ (fun _ => hsq),
      integrable_const (∫ x, ‖(‖f x‖ ^ 2)‖ ∂μ)⟩
  have weighted {g : X × X → ℝ} (hgm : Measurable g)
      (hgi : Integrable g (μ.prod μ)) (hg : ∀ p, 0 ≤ g p) :
      Integrable (fun p : X × X => ‖K p.1 p.2‖ * g p) (μ.prod μ) := by
    refine (hgi.const_mul B).mono'
      (hK.norm.mul hgm).aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg (K p.1 p.2)) (hg p))]
    exact mul_le_mul_of_nonneg_right (hB p.1 p.2) (hg p)
  have hleft : Integrable
      (fun p : X × X => ‖K p.1 p.2‖ * ‖f p.1‖ ^ 2) (μ.prod μ) :=
    weighted hm₁ hi₁ (fun p => sq_nonneg ‖f p.1‖)
  have hright : Integrable
      (fun p : X × X => ‖K p.1 p.2‖ * ‖f p.2‖ ^ 2) (μ.prod μ) :=
    weighted hm₂ hi₂ (fun p => sq_nonneg ‖f p.2‖)
  have hconj : Measurable (fun z : ℂ => conj z) :=
    (continuous_star : Continuous (star : ℂ → ℂ)).measurable
  have hform_m : Measurable
      (fun p : X × X => conj (f p.1) * K p.1 p.2 * f p.2) :=
    ((hconj.comp (hfm.comp measurable_fst)).mul hK).mul
      (hfm.comp measurable_snd)
  have hform : Integrable
      (fun p : X × X => conj (f p.1) * K p.1 p.2 * f p.2) (μ.prod μ) := by
    refine ((hleft.add hright).const_mul (1 / 2 : ℝ)).mono'
      hform_m.aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    change ‖conj (f p.1) * K p.1 p.2 * f p.2‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact weighted_am_gm (norm_nonneg (K p.1 p.2)) ‖f p.1‖ ‖f p.2‖
  exact kernel_quadratic_form_le_of_integrable hf hrow hcol hform hleft hright

end Gap
