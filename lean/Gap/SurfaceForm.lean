-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.SchurBound
public import Gap.TestGrowth
public import Gap.SchurPatch
public import Gap.Stationary
public import Gap.Tangent

@[expose] public section

noncomputable section
namespace Gap

open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace SurfaceForm

/-! Bounded integral operators. The first kernel argument is the output point.
The preliminary finite-measure bound below is used only to construct a continuous
linear map. It plays no role in the uniform estimate. -/

variable {E : Type*} [MeasurableSpace E]

structure UnitKernel (E : Type*) [MeasurableSpace E] where
  k : E → E → ℂ
  meas : Measurable (fun z : E × E => k z.1 z.2)
  bound : ∀ x p, ‖k x p‖ ≤ 1

namespace UnitKernel

variable (K : UnitKernel E) (μ σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ]

theorem meas_conj : Measurable (fun z : ℂ => conj z) :=
  (continuous_star : Continuous (star : ℂ → ℂ)).measurable

theorem meas_row (x : E) : Measurable (K.k x) :=
  K.meas.comp (measurable_const.prodMk measurable_id)

def flip : UnitKernel E where
  k p x := conj (K.k x p)
  meas := meas_conj.comp (K.meas.comp measurable_swap)
  bound p x := by rw [Complex.norm_conj]; exact K.bound x p

def eval (f : Lp ℂ 2 μ) (x : E) : ℂ :=
  ∫ p, K.k x p * f p ∂μ

theorem row_integrable (f : Lp ℂ 2 μ) (x : E) :
    Integrable (fun p => K.k x p * f p) μ := by
  refine ((Lp.memLp f).integrable one_le_two).norm.mono'
    ((K.meas_row x).mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (K.bound x p)

def massRoot (ν : Measure E) : ℝ :=
  (measureUnivNNReal ν : ℝ) ^ (2 : ENNReal).toReal⁻¹

theorem eval_bound (f : Lp ℂ 2 μ) (x : E) :
    ‖K.eval μ f x‖ ≤ massRoot μ * ‖f‖ := by
  have hm : MemLp (fun p => conj (K.k x p)) 2 μ :=
    MemLp.of_bound (meas_conj.comp (K.meas_row x)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Complex.norm_conj]; exact K.bound x p)
  let g := hm.toLp _
  have hg : ∀ᵐ p ∂μ, g p = conj (K.k x p) := hm.coeFn_toLp
  have hnorm : ‖g‖ ≤ massRoot μ := by
    have h : ∀ᵐ p ∂μ, ‖g p‖ ≤ 1 := by
      filter_upwards [hg] with p hp
      rw [hp, Complex.norm_conj]
      exact K.bound x p
    simpa only [mul_one, massRoot] using Lp.norm_le_of_ae_bound zero_le_one h
  have he : K.eval μ f x = ⟪g, f⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with p hp
    rw [RCLike.inner_apply, hp, starRingEnd_self_apply, mul_comm]
  rw [he]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

theorem eval_memLp (f : Lp ℂ 2 μ) : MemLp (K.eval μ f) 2 σ := by
  have hm : StronglyMeasurable (fun z : E × E => K.k z.1 z.2 * f z.2) :=
    (K.meas.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
  exact MemLp.of_bound hm.integral_prod_right'.aestronglyMeasurable _
    (ae_of_all _ (K.eval_bound μ f))

def lin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 σ where
  toFun f := (K.eval_memLp μ σ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(K.eval_memLp μ σ (f + g)).coeFn_toLp,
      Lp.coeFn_add ((K.eval_memLp μ σ f).toLp _) ((K.eval_memLp μ σ g).toLp _),
      (K.eval_memLp μ σ f).coeFn_toLp, (K.eval_memLp μ σ g).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, eval, eval, eval,
      ← integral_add (K.row_integrable μ f x) (K.row_integrable μ g x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with p hp
    rw [hp, Pi.add_apply, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(K.eval_memLp μ σ (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((K.eval_memLp μ σ f).toLp _),
      (K.eval_memLp μ σ f).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, eval, eval, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul, mul_left_comm]

def op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 σ :=
  (K.lin μ σ).mkContinuous (massRoot σ * massRoot μ) fun f => by
    rw [mul_assoc]
    have h : ∀ᵐ x ∂σ, ‖K.lin μ σ f x‖ ≤ massRoot μ * ‖f‖ := by
      filter_upwards [(K.eval_memLp μ σ f).coeFn_toLp] with x hx
      exact (congrArg norm hx).le.trans (K.eval_bound μ f x)
    exact Lp.norm_le_of_ae_bound (by unfold massRoot; positivity) h

theorem op_apply (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂σ, K.op μ σ f x = ∫ p, K.k x p * f p ∂μ :=
  (K.eval_memLp μ σ f).coeFn_toLp

theorem op_form (g : Lp ℂ 2 σ) (f : Lp ℂ 2 μ) :
    ⟪g, K.op μ σ f⟫_ℂ = ∫ x, ∫ p, conj (g x) * K.k x p * f p ∂μ ∂σ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.op_apply μ σ f] with x hx
  rw [RCLike.inner_apply, hx, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

/-- Fubini identifies the Hilbert adjoint with the conjugate transpose. -/
theorem op_adjoint : (K.op μ σ).adjoint = K.flip.op σ μ := by
  have hi (g : Lp ℂ 2 σ) (f : Lp ℂ 2 μ) : Integrable
      (fun z : E × E => conj (g z.1) * K.k z.1 z.2 * f z.2) (σ.prod μ) := by
    have hg := (Lp.memLp g).integrable one_le_two
    have hf := (Lp.memLp f).integrable one_le_two
    refine (hg.norm.mul_prod hf.norm).mono' ?_ ?_
    · exact (((meas_conj.comp ((Lp.stronglyMeasurable g).measurable.comp
        measurable_fst)).mul K.meas).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (K.bound _ _)) (norm_nonneg _)
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left, op_form,
    integral_integral_swap (f := fun x p => conj (g x) * K.k x p * f p) (hi g f),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.flip.op_apply σ μ g] with p hp
  rw [RCLike.inner_apply, hp, ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [flip, map_mul, starRingEnd_self_apply]
  ring

/-- Kernel of the product through the intermediate measure μ. -/
def product (L : UnitKernel E) (x y : E) : ℂ :=
  ∫ p, K.k x p * L.k p y ∂μ

theorem product_meas (L : UnitKernel E) :
    Measurable (fun z : E × E => K.product μ L z.1 z.2) := by
  have h : Measurable (fun z : (E × E) × E => K.k z.1.1 z.2 * L.k z.2 z.1.2) :=
    (K.meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (L.meas.comp (measurable_snd.prodMk measurable_fst.snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem product_bound (L : UnitKernel E) (x y : E) :
    ‖K.product μ L x y‖ ≤ μ.real univ := by
  calc
    _ ≤ ∫ p, ‖K.k x p * L.k p y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, (1 : ℝ) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const _) (ae_of_all _ fun p => ?_)
      change ‖K.k x p * L.k p y‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (K.bound x p)).trans (L.bound p y)
    _ = _ := by simp

theorem op_op_apply (L : UnitKernel E) (f : Lp ℂ 2 σ) :
    ∀ᵐ x ∂σ, K.op μ σ (L.op σ μ f) x = ∫ y, K.product μ L x y * f y ∂σ := by
  filter_upwards [K.op_apply μ σ (L.op σ μ f)] with x hx
  have hi : Integrable (fun z : E × E => K.k x z.1 * (L.k z.1 z.2 * f z.2)) (μ.prod σ) := by
    refine ((integrable_const (μ := μ) (1 : ℝ)).mul_prod
      ((Lp.memLp f).integrable one_le_two).norm).mono' ?_ ?_
    · exact (((K.meas_row x).comp measurable_fst).mul
        (L.meas.mul ((Lp.stronglyMeasurable f).measurable.comp
          measurable_snd))).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul (K.bound x z.1)
      (mul_le_of_le_one_left (norm_nonneg _) (L.bound _ _)) (by positivity) zero_le_one
  rw [hx]
  calc
    _ = ∫ p, ∫ y, K.k x p * (L.k p y * f y) ∂σ ∂μ := by
      apply integral_congr_ae
      filter_upwards [L.op_apply σ μ f] with p hp
      rw [hp, integral_const_mul]
    _ = _ := by
      rw [integral_integral_swap (f := fun p y => K.k x p * (L.k p y * f y)) hi]
      simp only [product, ← mul_assoc, integral_mul_const]

theorem op_op_form (L : UnitKernel E) (g f : Lp ℂ 2 σ) :
    ⟪g, K.op μ σ (L.op σ μ f)⟫_ℂ =
      ∫ x, ∫ y, conj (g x) * K.product μ L x y * f y ∂σ ∂σ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.op_op_apply μ σ L f] with x hx
  rw [RCLike.inner_apply, hx, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

omit [IsFiniteMeasure μ] in
/-- This identity also gives column bounds from an iterated a.e. row bound. -/
theorem norm_gram_symm (x y : E) :
    ‖K.product μ K.flip x y‖ = ‖K.product μ K.flip y x‖ := by
  rw [← Complex.norm_conj (K.product μ K.flip y x)]
  apply congrArg norm
  rw [product, product, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [flip, map_mul, starRingEnd_self_apply, mul_comm]

omit [IsFiniteMeasure σ] in
theorem integral_norm_sq (f : Lp ℂ 2 σ) :
    (∫ x, ‖f x‖ ^ 2 ∂σ) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ⟪f, f⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change ((‖f x‖ ^ 2 : ℝ) : ℂ) = ⟪f x, f x⟫_ℂ
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).symm
    _ = _ := by rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _

theorem quadratic_le_of_rows {M : ℝ}
    (hrow : ∀ᵐ x ∂σ, (∫ y, ‖K.product μ K.flip x y‖ ∂σ) ≤ M) (f : Lp ℂ 2 σ) :
    (⟪f, K.op μ σ ((K.op μ σ).adjoint f)⟫_ℂ).re ≤ M * ‖f‖ ^ 2 := by
  have hcol : ∀ᵐ y ∂σ, (∫ x, ‖K.product μ K.flip x y‖ ∂σ) ≤ M := by
    filter_upwards [hrow] with y hy
    simpa only [K.norm_gram_symm μ y] using hy
  rw [op_adjoint, op_op_form, ← integral_norm_sq]
  exact (Complex.re_le_norm _).trans (kernel_quadratic_form_le
    (K.product_meas μ K.flip) (K.product_bound μ K.flip) hrow hcol
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f))

/-- Only a.e. pairs are needed. The decay exponent has two spare powers
so the ball estimate suffices without an annular growth assumption. -/
theorem quadratic_le_of_decay [MetricSpace E] [OpensMeasurableSpace E]
    {n : ℕ} {G C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ x r, 0 < r → σ.real (Metric.ball x r) ≤ G * r ^ n)
    (hdec : ∀ᵐ x ∂σ, ∀ᵐ y ∂σ,
      ‖K.product μ K.flip x y‖ ≤ C * (1 + dist x y)⁻¹ ^ (n + 2))
    (f : Lp ℂ 2 σ) :
    (⟪f, K.op μ σ ((K.op μ σ).adjoint f)⟫_ℂ).re ≤ C * (2 * G) * ‖f‖ ^ 2 := by
  refine K.quadratic_le_of_rows μ σ ?_ f
  filter_upwards [hdec] with x hx
  calc
    _ ≤ ∫ y, C * (1 + dist x y)⁻¹ ^ (n + 2) ∂σ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((schur_row_integrable_of_ball_growth x (hball x)).const_mul C) hx
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (uniform_schur_row_bound hball x) hC

theorem product_integrable (L : UnitKernel E) (x y : E) :
    Integrable (fun p => K.k x p * L.k p y) μ := by
  have hm : Measurable (fun p => L.k p y) :=
    L.meas.comp (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound ((K.meas_row x).mul hm).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (K.bound x p)).trans (L.bound p y)

theorem product_row_integrable (L : UnitKernel E) (f : Lp ℂ 2 σ) (x : E) :
    Integrable (fun y => K.product μ L x y * f y) σ := by
  have hm : Measurable (K.product μ L x) :=
    (K.product_meas μ L).comp (measurable_const.prodMk measurable_id)
  refine (((Lp.memLp f).integrable one_le_two).norm.const_mul (μ.real univ)).mono'
    (hm.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (K.product_bound μ L x y) (norm_nonneg _)

/-- On the original density space the two products are integrated through σ. -/
theorem patchOperator_apply (L : UnitKernel E) (f : Lp ℂ 2 μ) :
    ∀ᵐ p ∂μ, patchOperator (K.op μ σ) (L.op μ σ) f p =
      ∫ q, (1 / (2 * Complex.I) : ℂ) *
        (K.flip.product σ L p q - L.flip.product σ K p q) * f q ∂μ := by
  let a := (1 / (2 * Complex.I) : ℂ)
  let g := K.flip.op σ μ (L.op μ σ f)
  let h := L.flip.op σ μ (K.op μ σ f)
  rw [patchOperator, K.op_adjoint, L.op_adjoint]
  filter_upwards [Lp.coeFn_smul a (g - h), Lp.coeFn_sub g h,
    K.flip.op_op_apply σ μ L f, L.flip.op_op_apply σ μ K f] with p hp hs hg hh
  change (a • (g - h)) p = _
  rw [hp, Pi.smul_apply, hs, Pi.sub_apply, smul_eq_mul]
  change a * (g p - h p) = _
  have hg' : g p = _ := hg
  have hh' : h p = _ := hh
  rw [hg', hh', ← integral_sub (K.flip.product_row_integrable σ μ L f p)
    (L.flip.product_row_integrable σ μ K f p), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [a, sub_mul, mul_assoc]

end UnitKernel

/-! The analytic input and the geometry are separate. The ambient space can be any
finite-dimensional real inner product space. We use measures on this space, so
a density is represented by an ordinary function and its values off the sphere
are immaterial. -/

variable {δ G : ℝ} {n : ℕ}

/-- Exactly the cutoff properties used in the operator estimate. The strip error
elsewhere in the paper requires additional information about the cutoff. -/
structure Amplitude (δ : ℝ) where
  a : ℝ → ℝ
  smooth : ContDiff ℝ ∞ a
  bound : ∀ t, |t| ≤ 1 → |a t| ≤ 1
  zero : ∀ t, |t| ≤ δ → a t = 0

def Amplitude.weighted (b : Amplitude δ) : Amplitude δ where
  a t := t * b.a t
  smooth := contDiff_id.mul b.smooth
  bound t ht := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (b.bound t ht)
  zero t ht := by rw [b.zero t ht, mul_zero]

/-- A concrete choice of the paper's cutoff. The squared argument keeps it
smooth through t = 0. The operator estimate works for any admissible profile. -/
def Amplitude.cutoff (hδ : 0 < δ) : Amplitude δ where
  a t := Real.smoothTransition ((t ^ 2 - δ ^ 2) / (3 * δ ^ 2))
  smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
  bound t _ := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  zero t ht := by
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply sub_nonpos.mpr
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2

theorem Amplitude.cutoff_even (hδ : 0 < δ) : Function.Even (cutoff hδ).a := by
  intro t
  simp only [cutoff, neg_sq]

theorem Amplitude.cutoff_mem (hδ : 0 < δ) (t : ℝ) : (cutoff hδ).a t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem Amplitude.cutoff_one (hδ : 0 < δ) {t : ℝ} (ht : 2 * δ ≤ |t|) :
    (cutoff hδ).a t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity : 0 < 3 * δ ^ 2)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * δ) ht 2
  rw [sq_abs] at hsq
  linarith only [hsq]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ball growth of exponent n (in §3, n = d - 1) and the one-sided chord
inequality on a single patch, with null sets allowed in both variables. -/
structure Patch (σ : Measure E) (δ G : ℝ) (n : ℕ) where
  N : E → E
  meas : Measurable N
  unit : ∀ᵐ x ∂σ, ‖N x‖ = 1
  chord : ∀ᵐ x ∂σ, ∀ᵐ y ∂σ, |⟪N x, x - y⟫_ℝ| ≤ δ / 4 * dist x y
  ball : ∀ x r, 0 < r → σ.real (Metric.ball x r) ≤ G * r ^ n

/-- Constructor for convex pieces. The opposing support-plane inequalities
and the small diameter of the normals give the chord estimate on the piece. -/
def Patch.of_support_planes {σ : Measure E} (N : E → E) (hN : Measurable N)
    {P : Set E} (hP : ∀ᵐ x ∂σ, x ∈ P) (hu : ∀ x ∈ P, ‖N x‖ = 1)
    (hs : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ ⟪N x, x - y⟫_ℝ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, ‖N x - N y‖ ≤ δ / 4)
    (hg : ∀ x r, 0 < r → σ.real (Metric.ball x r) ≤ G * r ^ n) : Patch σ δ G n where
  N := N
  meas := hN
  unit := hP.mono hu
  chord := by
    filter_upwards [hP] with x hx
    filter_upwards [hP] with y hy
    have hyx : ⟪N y, x - y⟫_ℝ ≤ 0 := by
      simpa only [← neg_sub x y, inner_neg_right, neg_nonneg] using hs y hy x hx
    rw [dist_eq_norm]
    exact (support_patch (hs x hx y hy) hyx (hd x hx y hy)).1
  ball := hg

def wave (p z : E) : ℂ := Complex.exp ((⟪p, z⟫_ℝ : ℂ) * Complex.I)

omit [MeasurableSpace E] in
theorem wave_sub (p x y : E) : wave p x * conj (wave p y) = wave p (x - y) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
  congr 1
  ring

/-- Frequency p is the last argument. The first two arguments range over unit
normals and provide a compact set of parameters for the amplitude. -/
def ampPair (b : Amplitude δ) (t : E × E × E) : ℝ :=
  b.a ⟪t.2.2, t.1⟫_ℝ * b.a ⟪t.2.2, t.2.1⟫_ℝ

omit [MeasurableSpace E] in
theorem ampPair_smooth (b : Amplitude δ) :
    ContDiff ℝ ∞ (ampPair (E := E) b) := by
  unfold ampPair
  exact (b.smooth.comp (contDiff_snd.snd.inner ℝ contDiff_fst)).mul
    (b.smooth.comp (contDiff_snd.snd.inner ℝ contDiff_snd.fst))

def oscillatory (μ : Measure E) (F : E × E × E → ℝ) (u w z : E) : ℂ :=
  ∫ p, (F (u, w, p) : ℂ) * wave p z ∂μ

/-- Squared spherical gradient of p ↦ ⟪p,v⟫ on the support of the amplitude.
Using the ambient closed support intersected with the sphere is sufficient. -/
def GradientBound (F : E × E × E → ℝ) (u w v : E) (η : ℝ) : Prop :=
  ∀ p : E, ‖p‖ = 1 → p ∈ tsupport (fun q => F (u, w, q)) →
    η ≤ ‖v - ⟪v, p⟫_ℝ • p‖ ^ 2

/-- External analytic input for surface measure μ. This is the sphere version of
Hörmander, *The Analysis of Linear Partial Differential Operators I*, Thm 7.7.1.
The specialization includes localization in a finite smooth atlas and uniform
derivative bounds on compact parameter sets. No wall, patch, or cutoff occurs in
this input. Only frequencies of length at least one need cancellation. -/
def NonstationaryPhase (μ : Measure E) : Prop :=
  ∀ (F : E × E × E → ℝ), ContDiff ℝ ∞ F →
  ∀ (m : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u w v : E), ‖u‖ = 1 → ‖w‖ = 1 → ‖v‖ = 1 → GradientBound F u w v η →
    ∀ R : ℝ, 1 ≤ R → ‖oscillatory μ F u w (R • v)‖ ≤ C * R⁻¹ ^ m

omit [MeasurableSpace E] in
/-- Vanishing on the strip excludes it, up to its edge, even for closed support. -/
theorem support_separation (b : Amplitude δ) (u w : E) :
    tsupport (fun p => ampPair b (u, w, p)) ⊆ {p | δ ≤ |⟪u, p⟫_ℝ|} := by
  refine closure_minimal ?_ (isClosed_le continuous_const
    (continuous_const.inner continuous_id).abs)
  intro p hp
  change δ ≤ |⟪u, p⟫_ℝ|
  by_contra! h
  have hz := b.zero ⟪p, u⟫_ℝ (by rw [real_inner_comm]; exact h.le)
  exact hp (by simp only [ampPair, hz, zero_mul])

omit [MeasurableSpace E] in
/-- The left normal alone suffices. The separation from both poles is
3δ/4 and the normalized squared gradient is at least 9δ²/32. -/
theorem patch_gradient (b : Amplitude δ) (hδ : 0 < δ) {u w x y : E}
    (hu : ‖u‖ = 1) (hxy : x ≠ y)
    (hc : |⟪u, x - y⟫_ℝ| ≤ δ / 4 * dist x y) :
    GradientBound (ampPair b) u w (‖x - y‖⁻¹ • (x - y)) ((3 * δ / 4) ^ 2 / 2) := by
  intro p hp hs
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hv : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  have hn : |⟪u, ‖x - y‖⁻¹ • (x - y)⟫_ℝ| ≤ δ / 4 := by
    rw [dist_eq_norm] at hc
    rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hz), mul_comm,
      ← div_eq_mul_inv, div_le_iff₀ hz]
    exact hc
  obtain ⟨hm, hp'⟩ := nonstationary hu (support_separation b u w hs) hn
  exact spherical_gradient_truncation_lower_bound hp hv (by positivity) hm hp'

/-! The actual wave operator and its Gram kernel. -/

/-- The auxiliary representative is bounded everywhere. For a.e. unit p and
unit N the indicator is one, including at the two endpoints. -/
def Amplitude.ext (b : Amplitude δ) (t : ℝ) : ℝ := if |t| ≤ 1 then b.a t else 0

theorem Amplitude.meas_ext (b : Amplitude δ) : Measurable b.ext :=
  b.smooth.continuous.measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    measurable_const

variable [FiniteDimensional ℝ E] [BorelSpace E]
variable {σ μ : Measure E}

namespace Patch

variable (S : Patch σ δ G n) (b : Amplitude δ)

def kernel : UnitKernel E where
  k x p := (b.ext ⟪p, S.N x⟫_ℝ : ℂ) * wave p x
  meas := by
    have h : Measurable (fun z : E × E => ⟪z.2, S.N z.1⟫_ℝ) :=
      measurable_snd.inner (S.meas.comp measurable_fst)
    exact (Complex.continuous_ofReal.measurable.comp (b.meas_ext.comp h)).mul
      (show Continuous (fun z : E × E => wave z.2 z.1) by unfold wave; fun_prop).measurable
  bound x p := by
    rw [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Amplitude.ext]
    split
    · exact b.bound _ ‹_›
    · simp

theorem kernel_eq {x p : E} (hx : ‖S.N x‖ = 1) (hp : ‖p‖ = 1) :
    (S.kernel b).k x p = (b.a ⟪p, S.N x⟫_ℝ : ℂ) * wave p x := by
  have ht : |⟪p, S.N x⟫_ℝ| ≤ 1 := by
    simpa only [hp, hx, one_mul] using abs_real_inner_le_norm p (S.N x)
  simp only [kernel, Amplitude.ext, ht, ↓reduceIte]

variable [IsFiniteMeasure σ] [IsFiniteMeasure μ]

/-- The patch map for the amplitude b. Use b.weighted for the normal factor. -/
def sphereMap (μ : Measure E) [IsFiniteMeasure μ] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 σ :=
  (S.kernel b).op μ σ

theorem sphereMap_apply (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂σ, S.sphereMap b μ f x =
      ∫ p, (b.a ⟪p, S.N x⟫_ℝ : ℂ) * wave p x * f p ∂μ := by
  filter_upwards [S.unit, (S.kernel b).op_apply μ σ f] with x hx he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [hμ] with p hp
  rw [S.kernel_eq b hx hp]

omit [IsFiniteMeasure σ] [IsFiniteMeasure μ] in
/-- Product of the two kernels gives the phase at the difference x - y. -/
theorem gram_eq (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) {x y : E}
    (hx : ‖S.N x‖ = 1) (hy : ‖S.N y‖ = 1) :
    (S.kernel b).product μ (S.kernel b).flip x y =
      oscillatory μ (ampPair b) (S.N x) (S.N y) (x - y) := by
  apply integral_congr_ae
  filter_upwards [hμ] with p hp
  change (S.kernel b).k x p * conj ((S.kernel b).k y p) =
    ((b.a ⟪p, S.N x⟫_ℝ * b.a ⟪p, S.N y⟫_ℝ : ℝ) : ℂ) * wave p (x - y)
  rw [S.kernel_eq b hx hp, S.kernel_eq b hy hp, map_mul, Complex.conj_ofReal,
    Complex.ofReal_mul, ← wave_sub]
  ring

/-- The full sesquilinear TT* identity, in particular the quadratic identity
when g = f. All exchanges of integrals are justified above. -/
theorem ttStar_form (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (g f : Lp ℂ 2 σ) :
    ⟪g, S.sphereMap b μ ((S.sphereMap b μ).adjoint f)⟫_ℂ =
      ∫ x, ∫ y, conj (g x) * oscillatory μ (ampPair b) (S.N x) (S.N y) (x - y) *
        f y ∂σ ∂σ := by
  rw [sphereMap, UnitKernel.op_adjoint, UnitKernel.op_op_form]
  apply integral_congr_ae
  filter_upwards [S.unit] with x hx
  apply integral_congr_ae
  filter_upwards [S.unit] with y hy
  rw [S.gram_eq b hμ hx hy]

end Patch

/-! From large frequencies to a uniform patch estimate. -/

/-- A single application of the published input with fixed profile, order and
gradient threshold. C is fixed before specifying any patch. -/
def LargeFrequencyBound (μ : Measure E) (b : Amplitude δ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ (u w v : E), ‖u‖ = 1 → ‖w‖ = 1 → ‖v‖ = 1 →
    GradientBound (ampPair b) u w v ((3 * δ / 4) ^ 2 / 2) →
    ∀ R : ℝ, 1 ≤ R → ‖oscillatory μ (ampPair b) u w (R • v)‖ ≤ C * R⁻¹ ^ m

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem NonstationaryPhase.specialize (h : NonstationaryPhase μ) (hδ : 0 < δ)
    (b : Amplitude δ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ LargeFrequencyBound μ b m C :=
  h (ampPair b) (ampPair_smooth b) m _ (by positivity)

/-- The short-distance estimate is valid also for r = 0. -/
theorem extend_decay {s r B C : ℝ} {m : ℕ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hs : s ≤ B) (h : 1 ≤ r → s ≤ C * r⁻¹ ^ m) :
    s ≤ max B C * 2 ^ m * (1 + r)⁻¹ ^ m := by
  have hmax : 0 ≤ max B C := hC.trans (le_max_right _ _)
  rw [mul_assoc, ← mul_pow]
  by_cases h1 : 1 ≤ r
  · have hpos : 0 < r := zero_lt_one.trans_le h1
    have hle : r⁻¹ ≤ 2 * (1 + r)⁻¹ := by
      field_simp
      linarith
    exact (h h1).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (by positivity) hle m) (by positivity) hmax)
  · have hle : 1 ≤ 2 * (1 + r)⁻¹ := by
      field_simp
      linarith
    exact (hs.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right hmax (one_le_pow₀ hle))

/-- The common constant in the Gram kernel estimate after adding short chords. -/
def decayConstant (μ : Measure E) (m : ℕ) (C : ℝ) : ℝ :=
  max (μ.real univ) C * 2 ^ m

namespace Patch

variable [IsFiniteMeasure μ] [IsFiniteMeasure σ]
variable (S : Patch σ δ G n) (b : Amplitude δ)

omit [IsFiniteMeasure σ] in
theorem gram_decay (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (hδ : 0 < δ)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (hphase : LargeFrequencyBound μ b m C) :
    ∀ᵐ x ∂σ, ∀ᵐ y ∂σ, ‖(S.kernel b).product μ (S.kernel b).flip x y‖ ≤
      decayConstant μ m C * (1 + dist x y)⁻¹ ^ m := by
  filter_upwards [S.unit, S.chord] with x hx hc
  filter_upwards [S.unit, hc] with y hy hxy
  refine extend_decay dist_nonneg hC ((S.kernel b).product_bound μ _ x y) ?_
  intro hfar
  have hne : x ≠ y := dist_pos.mp (zero_lt_one.trans_le hfar)
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hv : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  have h := hphase (S.N x) (S.N y) _ hx hy hv (patch_gradient b hδ hx hne hxy) _ hfar
  rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ hz.ne', one_smul] at h
  rw [S.gram_eq b hμ hx hy, dist_eq_norm]
  exact h

/-- The Schur estimate with its explicit dependence on the growth constant. -/
theorem ttStar_le (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (hδ : 0 < δ)
    {C : ℝ} (hC : 0 ≤ C) (hphase : LargeFrequencyBound μ b (n + 2) C)
    (f : Lp ℂ 2 σ) :
    (⟪f, S.sphereMap b μ ((S.sphereMap b μ).adjoint f)⟫_ℂ).re ≤
      decayConstant μ (n + 2) C * (2 * G) * ‖f‖ ^ 2 :=
  (S.kernel b).quadratic_le_of_decay μ σ
    (by unfold decayConstant; positivity) S.ball (S.gram_decay b hμ hδ hC hphase) f

theorem norm_sphereMap_le (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (hδ : 0 < δ)
    {C : ℝ} (hC : 0 ≤ C) (hphase : LargeFrequencyBound μ b (n + 2) C) :
    ‖S.sphereMap b μ‖ ≤ Real.sqrt (decayConstant μ (n + 2) C * (2 * G)) :=
  patch_opNorm_le_sqrt _ (S.ttStar_le b hμ hδ hC hphase)

/-- The order of the two factors gives the sign (q - p) · N in §3. -/
def commutator (μ : Measure E) [IsFiniteMeasure μ] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  patchOperator (S.sphereMap b μ) (S.sphereMap b.weighted μ)

theorem norm_commutator_le (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (hδ : 0 < δ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : LargeFrequencyBound μ b (n + 2) C)
    (hd : LargeFrequencyBound μ b.weighted (n + 2) D) :
    ‖S.commutator b μ‖ ≤
      max (decayConstant μ (n + 2) C) (decayConstant μ (n + 2) D) * (2 * G) := by
  have hG : 0 ≤ G := by
    simpa only [one_pow, mul_one] using
      (measureReal_nonneg.trans (S.ball 0 1 zero_lt_one))
  refine norm_patchOperator_le _ _ (by unfold decayConstant; positivity) ?_ ?_
  · intro f
    exact (S.ttStar_le b hμ hδ hC hc f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity)) (sq_nonneg _))
  · intro f
    exact (S.ttStar_le b.weighted hμ hδ hD hd f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity)) (sq_nonneg _))

end Patch

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem wave_sub_left (p q x : E) : wave q x * conj (wave p x) = wave (q - p) x := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
  congr 1
  ring

section Euclidean

open scoped RealInnerProductSpace
local notation "Space" d:max => (EuclideanSpace ℝ (Fin d))
variable {d : ℕ} {μ σ : Measure (Space d)}

/-- Verbatim copy of the defining integral from WallPair, so the bridge to
Gap.cutWall needs only definitional equality. -/
def cutWall (σ : Measure (Space d)) (N : Space d → Space d) (b : ℝ → ℝ)
    (p q : Space d) : ℂ :=
  ∫ x, (⟪q - p, N x⟫ : ℂ) / (2 * Complex.I) *
    (b ⟪p, N x⟫ : ℂ) * (b ⟪q, N x⟫ : ℂ) *
    Complex.exp ((⟪q - p, x⟫ : ℂ) * Complex.I) ∂σ

namespace Patch

variable [IsFiniteMeasure σ] (S : Patch σ δ G n) (b : Amplitude δ)

/-- Both boundary products are integrable separately. The subtraction leaves
precisely the factor (q - p) · N, also fixing the sign of the exponential. -/
theorem cutWall_eq {p q : Space d} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    cutWall σ S.N b.a p q =
      (1 / (2 * Complex.I) : ℂ) *
        ((S.kernel b).flip.product σ (S.kernel b.weighted) p q -
          (S.kernel b.weighted).flip.product σ (S.kernel b) p q) := by
  rw [UnitKernel.product, UnitKernel.product,
    ← integral_sub ((S.kernel b).flip.product_integrable σ (S.kernel b.weighted) p q)
      ((S.kernel b.weighted).flip.product_integrable σ (S.kernel b) p q),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [S.unit] with x hx
  rw [← show wave (q - p) x = Complex.exp ((⟪q - p, x⟫_ℝ : ℂ) * Complex.I) from rfl,
    ← wave_sub_left]
  simp only [UnitKernel.flip, S.kernel_eq b hx hp, S.kernel_eq b hx hq,
    S.kernel_eq b.weighted hx hp, S.kernel_eq b.weighted hx hq]
  simp only [Amplitude.weighted, Complex.ofReal_mul, map_mul, Complex.conj_ofReal,
    inner_sub_left, Complex.ofReal_sub]
  ring

variable [IsFiniteMeasure μ]

theorem commutator_apply (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Lp ℂ 2 μ) :
    ∀ᵐ p ∂μ, S.commutator b μ f p = ∫ q, cutWall σ S.N b.a p q * f q ∂μ := by
  filter_upwards [hμ, (S.kernel b).patchOperator_apply μ σ (S.kernel b.weighted) f]
    with p hp he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [hμ] with q hq
  rw [S.cutWall_eq b hp hq]

theorem commutator_form (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (g f : Lp ℂ 2 μ) :
    ⟪g, S.commutator b μ f⟫_ℂ =
      ∫ p, ∫ q, conj (g p) * cutWall σ S.N b.a p q * f q ∂μ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [S.commutator_apply b hμ f] with p hp
  rw [RCLike.inner_apply', hp, ← integral_const_mul]
  simp only [mul_assoc]

end Patch

end Euclidean

/-- Section 3, one patch. The constant is chosen before G, σ and the normal
field. It is independent of patch mass, diameter and any partition cardinality.
For Euclidean d-space use n = d - 1 and surface measure μ on the unit sphere. -/
theorem uniform_commutator_bound [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (hphase : NonstationaryPhase μ) (hδ : 0 < δ) (b : Amplitude δ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {G : ℝ} {σ : Measure E} [IsFiniteMeasure σ] (S : Patch σ δ G n),
      ‖S.commutator b μ‖ ≤ M * (2 * G) := by
  obtain ⟨C, hC, hc⟩ := hphase.specialize hδ b (n + 2)
  obtain ⟨D, hD, hd⟩ := hphase.specialize hδ b.weighted (n + 2)
  refine ⟨max (decayConstant μ (n + 2) C) (decayConstant μ (n + 2) D),
    by unfold decayConstant; positivity, ?_⟩
  intro G σ hσ S
  exact S.norm_commutator_le b hμ hδ hC hD hc hd

end SurfaceForm
end Gap
