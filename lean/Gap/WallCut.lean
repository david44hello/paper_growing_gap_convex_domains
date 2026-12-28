-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Cutoff
public import Gap.StripTrace
public import Gap.TraceDiagonal

/-!
# Wall cutoff in Sections 3 and 7

* `sum_abs_sub_le_full` removes a tangential strip on the whole wall.
* `sum_abs_sub_le` also discards the complement of a measurable set.
* `form_eq_kernel` identifies the complex form with the boundary kernel.
* `truncated_of_action` combines the trace estimate with separate
  boundary, spectral and operator inputs. `truncated_of_energy` takes
  the two squared transform bounds as its analytic input.

The trace estimate is formulated as a uniform bound on absolute
diagonal sums over finite selections from any Hilbert basis. It uses
Bessel's inequality before integration. No convexity is needed.
-/

@[expose] public section

namespace Gap
namespace WallCut

open MeasureTheory Set Filter PlaneWave
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

variable {d : ℕ} {μ σ : Measure (E d)} [IsFiniteMeasure μ] [IsFiniteMeasure σ]

/-- The argument only uses measurability and the range of the multiplier.
The constant function one gives the original wall formula. -/
structure Multiplier where
  b : ℝ → ℝ
  meas : Measurable b
  bounds : ∀ t, b t ∈ Icc (0 : ℝ) 1

def full : Multiplier := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

/-- The strip is taken in the ambient frequency space. The sphere support
of the measure is a separate input. -/
def strip (δ : ℝ) (n : E d) : Set (E d) := {p : E d | |⟪p, n⟫| < 2 * δ}

theorem measurableSet_strip (δ : ℝ) (n : E d) : MeasurableSet (strip δ n) :=
  isOpen_lt (by fun_prop : Continuous fun p => |⟪p, n⟫|) continuous_const |>.measurableSet

/-- At a fixed wall point the two uncut factors are indexed by
`false` (plane wave u) and `true` (normal component v). -/
def wave (j : Bool) (n x p : E d) : ℂ :=
  (if j then (⟪p, n⟫ : ℂ) else 1) * a (-x) p

def weighted (w : Multiplier) (j : Bool) (n x p : E d) : ℂ :=
  (w.b ⟪p, n⟫ : ℂ) * wave j n x p

@[simp] theorem weighted_full (j : Bool) (n x p : E d) :
    weighted full j n x p = wave j n x p := by
  simp [weighted, full]

theorem norm_wave (j : Bool) (n x p : E d) (hp : ‖p‖ = 1) :
    ‖wave j n x p‖ ≤ max ‖n‖ 1 := by
  cases j
  · simp [wave]
  · simp only [wave, ite_true, norm_mul, norm_a, mul_one, Complex.norm_real]
    exact (norm_inner_le_norm (𝕜 := ℝ) p n).trans (by rw [hp, one_mul]; exact le_max_left _ _)

theorem norm_weighted (w : Multiplier) (j : Bool) (n x p : E d) (hp : ‖p‖ = 1) :
    ‖weighted w j n x p‖ ≤ max ‖n‖ 1 := by
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.bounds _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (w.bounds _).2).trans (norm_wave j n x p hp)

theorem measurable_weighted (w : Multiplier) (j : Bool) {X : Type*} [MeasurableSpace X]
    {n x p : X → E d} (hn : Measurable n) (hx : Measurable x) (hp : Measurable p) :
    Measurable fun y => weighted w j (n y) (x y) (p y) := by
  have hb := w.meas
  cases j <;> simp only [weighted, wave, a, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

variable (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)

include hμ in
theorem memLp_weighted (w : Multiplier) (j : Bool) (n x : E d) :
    MemLp (weighted w j n x) 2 μ := by
  refine MemLp.of_bound (measurable_weighted w j (n := fun _ => n)
    (x := fun _ => x) measurable_const measurable_const measurable_id).aestronglyMeasurable
    (max ‖n‖ 1) ?_
  filter_upwards [hμ] with p hp
  exact norm_weighted w j n x p hp

/-- The two wall vectors in complex L². Unit length of the normal
will only be needed for estimates, and may hold almost everywhere. -/
def vec (w : Multiplier) (j : Bool) (n x : E d) : Lp ℂ 2 μ :=
  (memLp_weighted hμ w j n x).toLp _

theorem vec_ae (w : Multiplier) (j : Bool) (n x : E d) :
    ⇑(vec hμ w j n x) =ᵐ[μ] weighted w j n x :=
  (memLp_weighted hμ w j n x).coeFn_toLp

/-- All four vectors have norm at most the square root of the frequency mass. -/
theorem norm_vec_le (w : Multiplier) (j : Bool) {n : E d} (hn : ‖n‖ = 1) (x : E d) :
    ‖vec hμ w j n x‖ ≤ Real.sqrt (μ.real univ) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec hμ w j n x)), vec, norm_sq_toLp]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∫ _p : E d, (1 : ℝ) ∂μ := by
      refine integral_mono_ae (memLp_weighted hμ w j n x).norm.integrable_sq
        (integrable_const _) ?_
      filter_upwards [hμ] with p hp
      have h := norm_weighted w j n x p hp
      rw [hn, max_self] at h
      exact pow_le_one₀ (norm_nonneg _) h
    _ = _ := by simp

/-- A difference vector is supported in the strip. In applying `strip_factor`,
we use a representative vanishing off the sphere so the bound is global. -/
theorem norm_vec_sub_le (w : Multiplier) {δ : ℝ}
    (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (j : Bool) {n : E d} (hn : ‖n‖ = 1) (x : E d) :
    ‖vec hμ full j n x - vec hμ w j n x‖ ≤ Real.sqrt (μ.real (strip δ n)) := by
  classical
  let g := fun p : E d => if ‖p‖ = 1 then wave j n x p else 0
  have hg : ∀ p, ‖g p‖ ≤ 1 := by
    intro p
    by_cases hp : ‖p‖ = 1
    · simpa only [g, ite_eq_left hp, hn, max_self] using norm_wave j n x p hp
    · simp [g, hp]
  refine le_trans (le_of_eq ?_) (strip_factor (measurableSet_strip δ n)
    (measure_ne_top μ _) (fun p => w.b ⟪p, n⟫) (fun p => w.bounds _)
    (fun p hp => hoff _ (le_of_not_gt hp)) g hg)
  rw [norm_eq_sqrt_real_inner, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hμ, Lp.coeFn_sub (vec hμ full j n x) (vec hμ w j n x),
    vec_ae hμ full j n x, vec_ae hμ w j n x] with p hp hsub h₁ h₂
  rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply, h₁, h₂, weighted_full,
    weighted, sub_mul, one_mul, show g p = wave j n x p from ite_eq_left hp]

theorem inner_vec (w : Multiplier) (j : Bool) (n x : E d) (f : Lp ℂ 2 μ) :
    inner ℂ f (vec hμ w j n x) = ∫ p, conj (f p) * weighted w j n x p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vec_ae hμ w j n x] with p hp
  rw [hp, RCLike.inner_apply']

/-- Measurability of the coefficients follows directly by parameter integration. -/
theorem measurable_inner_vec {N : E d → E d} (hN : Measurable N)
    (w : Multiplier) (j : Bool) (f : Lp ℂ 2 μ) :
    Measurable fun x => inner ℂ f (vec hμ w j (N x) x) := by
  simp_rw [inner_vec]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hf := (Lp.stronglyMeasurable f).measurable
  exact ((continuous_star.measurable.comp (hf.comp measurable_snd)).mul
    (measurable_weighted w j (hN.comp measurable_fst) measurable_fst
      measurable_snd)).stronglyMeasurable

omit [IsFiniteMeasure σ] in
theorem aestronglyMeasurable_inner_vec {N : E d → E d} (hN : AEMeasurable N σ)
    (w : Multiplier) (j : Bool) (f : Lp ℂ 2 μ) :
    AEStronglyMeasurable (fun x => inner ℂ f (vec hμ w j (N x) x)) σ := by
  refine (measurable_inner_vec hμ hN.measurable_mk w j f).aestronglyMeasurable.congr ?_
  filter_upwards [hN.ae_eq_mk] with x hx
  rw [hx]

/-! ## Rank-one forms on the wall -/

/-- First slot is the input factor. This product gives the diagonal
of the rank-one map sending f to ⟪V,f⟫ U, integrated over the wall. -/
def rank (σ : Measure (E d)) (V U : E d → Lp ℂ 2 μ) (f : Lp ℂ 2 μ) : ℂ :=
  ∫ x, star (inner ℂ f (V x)) * inner ℂ f (U x) ∂σ

/-- The local estimates needed for one factor. No basis is fixed here. -/
structure Control (σ : Measure (E d)) (V : E d → Lp ℂ 2 μ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  meas : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun x => inner ℂ f (V x)) σ
  bound : ∀ᵐ x ∂σ, ‖V x‖ ≤ A

variable {U V U' V' : E d → Lp ℂ 2 μ} {A B D : ℝ}

omit [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem Control.restrict (hv : Control σ V A) (S : Set (E d)) :
    Control (σ.restrict S) V A :=
  ⟨hv.nonneg, fun f => (hv.meas f).restrict, ae_restrict_of_ae hv.bound⟩

omit [IsFiniteMeasure μ] in
theorem Control.integrable (hv : Control σ V A) (hu : Control σ U B) (f : Lp ℂ 2 μ) :
    Integrable (fun x => star (inner ℂ f (V x)) * inner ℂ f (U x)) σ := by
  refine (integrable_const (‖f‖ * A * (‖f‖ * B))).mono'
    ((hv.meas f).star.mul (hu.meas f)) ?_
  filter_upwards [hv.bound, hu.bound] with x hx hy
  rw [norm_mul, norm_star]
  exact mul_le_mul
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) hv.nonneg)

variable (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (s : Finset ℕ)

omit [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem Control.bessel (hv : Control σ V A) :
    ∀ᵐ x ∂σ, ∑ i ∈ s, ‖inner ℂ (basis i) (V x)‖ ^ 2 ≤ A ^ 2 := by
  filter_upwards [hv.bound] with x hx
  exact (basis.orthonormal.sum_inner_products_le (V x)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)

omit [IsFiniteMeasure μ] in
theorem rank_sum_le (hv : Control σ V A) (hu : Control σ U B) :
    ∑ i ∈ s, ‖rank σ V U (basis i)‖ ≤ A * B * σ.real univ :=
  nuclear_trace_norm_bound s (fun i x => inner ℂ (basis i) (V x))
    (fun i x => inner ℂ (basis i) (U x)) hv.nonneg hu.nonneg
    (fun i _ => hv.integrable hu (basis i)) (hv.bessel basis s) (hu.bessel basis s)

omit [IsFiniteMeasure μ] in
/-- Replace one factor at a time. Every summand of the error has one
small factor and one bounded factor. -/
theorem rank_sub_sum_le (hv : Control σ V A) (hu : Control σ U A)
    (hv' : Control σ V' A) (hu' : Control σ U' A)
    (hdv : Control σ (V - V') D) (hdu : Control σ (U - U') D) :
    ∑ i ∈ s, ‖rank σ V U (basis i) - rank σ V' U' (basis i)‖ ≤
      2 * A * D * σ.real univ := by
  have hsplit (f : Lp ℂ 2 μ) :
      rank σ V U f - rank σ V' U' f =
        rank σ (V - V') U f + rank σ V' (U - U') f := by
    unfold rank
    rw [← integral_sub (hv.integrable hu f) (hv'.integrable hu' f),
      ← integral_add (hdv.integrable hu f) (hv'.integrable hdu f)]
    apply integral_congr_ae
    exact .of_forall fun x => by simp only [Pi.sub_apply, inner_sub_right, star_sub]; ring
  simp_rw [hsplit]
  refine le_trans (Finset.sum_le_sum fun i _ => norm_add_le _ _) ?_
  rw [Finset.sum_add_distrib]
  exact (add_le_add (rank_sum_le basis s hdv hu) (rank_sum_le basis s hv' hdu)).trans_eq
    (by ring)

omit [IsFiniteMeasure μ] in
/-- Integrating the original product over the two parts of the wall
separates the cost of discarding points from that of cutting directions. -/
theorem rank_restrict_sum_le {S : Set (E d)} (hS : MeasurableSet S)
    (hv : Control σ V A) (hu : Control σ U A)
    (hv' : Control (σ.restrict S) V' A) (hu' : Control (σ.restrict S) U' A)
    (hdv : Control (σ.restrict S) (V - V') D) (hdu : Control (σ.restrict S) (U - U') D) :
    ∑ i ∈ s, ‖rank σ V U (basis i) - rank (σ.restrict S) V' U' (basis i)‖ ≤
      A * A * σ.real Sᶜ + 2 * A * D * σ.real S := by
  have hsplit (f : Lp ℂ 2 μ) :
      rank σ V U f - rank (σ.restrict S) V' U' f =
        rank (σ.restrict Sᶜ) V U f +
          (rank (σ.restrict S) V U f - rank (σ.restrict S) V' U' f) := by
    unfold rank
    rw [← integral_add_compl hS (hv.integrable hu f)]
    ring
  simp_rw [hsplit]
  refine le_trans (Finset.sum_le_sum fun i _ => norm_add_le _ _) ?_
  rw [Finset.sum_add_distrib]
  have h := add_le_add (rank_sum_le basis s (hv.restrict Sᶜ) (hu.restrict Sᶜ))
    (rank_sub_sum_le basis s (hv.restrict S) (hu.restrict S) hv' hu' hdv hdu)
  simpa only [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h

/-! ## Wall diagonals -/

variable (N : E d → E d)

/-- With j = false this is b(p·N x) u_x, and with j = true it is b(p·N x) v_x. -/
def factor (w : Multiplier) (j : Bool) (x : E d) : Lp ℂ 2 μ :=
  vec hμ w j (N x) x

variable {N}

omit [IsFiniteMeasure σ] in
theorem factor_control (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) (j : Bool) :
    Control σ (factor hμ N w j) (Real.sqrt (μ.real univ)) := by
  refine ⟨Real.sqrt_nonneg _, aestronglyMeasurable_inner_vec hμ hN w j, ?_⟩
  filter_upwards [hn] with x hx
  exact norm_vec_le hμ w j hx x

omit [IsFiniteMeasure σ] in
theorem diff_control (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) {δ T : ℝ} (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (hstrip : ∀ᵐ x ∂σ, μ.real (strip δ (N x)) ≤ T) (j : Bool) :
    Control σ (factor hμ N full j - factor hμ N w j) (Real.sqrt T) := by
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · intro f
    simp only [Pi.sub_apply, inner_sub_right, factor]
    exact (aestronglyMeasurable_inner_vec hμ hN full j f).sub
      (aestronglyMeasurable_inner_vec hμ hN w j f)
  · filter_upwards [hn, hstrip] with x hx hstripx
    exact (norm_vec_sub_le hμ w hoff j hx x).trans (Real.sqrt_le_sqrt hstripx)

variable (σ N)

/-- The two boundary rank-one integrals, in the order q·N minus p·N.
Take σ on the entire wall and `full` for the original form. Take
σ restricted to S and the chosen window for the truncated form. -/
def form (w : Multiplier) (f : Lp ℂ 2 μ) : ℂ :=
  (rank σ (factor hμ N w true) (factor hμ N w false) f -
    rank σ (factor hμ N w false) (factor hμ N w true) f) / (2 * Complex.I)

/-- Real diagonal for an arbitrary test vector. -/
def diag (w : Multiplier) (f : Lp ℂ 2 μ) : ℝ :=
  (form σ hμ N w f).re

omit [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem rank_swap (V U : E d → Lp ℂ 2 μ) (f : Lp ℂ 2 μ) :
    rank σ U V f = conj (rank σ V U f) := by
  unfold rank
  rw [← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun x => by simp [mul_comm]

omit [IsFiniteMeasure σ] in
theorem form_eq_im (w : Multiplier) (f : Lp ℂ 2 μ) :
    form σ hμ N w f =
      ((rank σ (factor hμ N w true) (factor hμ N w false) f).im : ℂ) := by
  unfold form
  rw [rank_swap σ (factor hμ N w true) (factor hμ N w false),
    div_eq_iff (by simp : (2 : ℂ) * Complex.I ≠ 0)]
  apply Complex.ext <;> simp
  ring

omit [IsFiniteMeasure σ] in
theorem diag_eq_im (w : Multiplier) (f : Lp ℂ 2 μ) :
    diag σ hμ N w f = (rank σ (factor hμ N w true) (factor hμ N w false) f).im := by
  rw [diag, form_eq_im, Complex.ofReal_re]

variable {σ N}

/-- The split by actual discarded mass and retained mass. The strip
bound T need only hold almost everywhere on the retained part. -/
theorem sum_abs_sub_le_masses (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    {S : Set (E d)} (hS : MeasurableSet S)
    (w : Multiplier) {δ T : ℝ} (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (hstrip : ∀ᵐ x ∂σ.restrict S, μ.real (strip δ (N x)) ≤ T) :
    ∑ i ∈ s, |diag σ hμ N full (basis i) - diag (σ.restrict S) hμ N w (basis i)| ≤
      μ.real univ * σ.real Sᶜ + 2 * Real.sqrt (μ.real univ) * Real.sqrt T * σ.real S := by
  have hc := factor_control hμ hN hn
  have hd := diff_control hμ hN.restrict (ae_restrict_of_ae (s := S) hn) w hoff hstrip
  have h := rank_restrict_sum_le basis s hS (hc full true) (hc full false)
    ((hc w true).restrict S) ((hc w false).restrict S) (hd true) (hd false)
  rw [Real.mul_self_sqrt measureReal_nonneg] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  rw [diag_eq_im, diag_eq_im, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

/-- Section 3. No wall points are discarded. -/
theorem sum_abs_sub_le_full (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) {δ C : ℝ} (hC : 0 ≤ C)
    (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (hstrip : ∀ n : E d, ‖n‖ = 1 → μ.real (strip δ n) ≤ C * δ) :
    ∑ i ∈ s, |diag σ hμ N full (basis i) - diag σ hμ N w (basis i)| ≤
      2 * Real.sqrt (μ.real univ) * Real.sqrt C * Real.sqrt δ * σ.real univ := by
  have h := sum_abs_sub_le_masses hμ basis s hN hn MeasurableSet.univ w hoff
    (T := C * δ) (ae_restrict_of_ae (hn.mono fun x hx => hstrip (N x) hx))
  simpa [Real.sqrt_mul hC, mul_assoc] using h

/-- A positive common constant even if the frequency mass is zero. -/
def errorConst (μ : Measure (E d)) (C : ℝ) : ℝ :=
  1 + μ.real univ + 2 * Real.sqrt (μ.real univ) * Real.sqrt C

omit [IsFiniteMeasure μ] in
theorem errorConst_pos (μ : Measure (E d)) (C : ℝ) : 0 < errorConst μ C := by
  unfold errorConst
  positivity

/-- Section 7. The only geometric inputs are the discarded mass and
the uniform strip estimate for unit normals. The test set can in
particular index any finite selection of positive eigenvectors. -/
theorem sum_abs_sub_le (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    {S : Set (E d)} (hS : MeasurableSet S)
    (w : Multiplier) {δ C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hdiscard : σ.real Sᶜ ≤ η * σ.real univ)
    (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (hstrip : ∀ n : E d, ‖n‖ = 1 → μ.real (strip δ n) ≤ C * δ) :
    ∑ i ∈ s, |diag σ hμ N full (basis i) - diag (σ.restrict S) hμ N w (basis i)| ≤
      errorConst μ C * (η + Real.sqrt δ) * σ.real univ := by
  refine le_trans (sum_abs_sub_le_masses hμ basis s hN hn hS w hoff
    (T := C * δ) (ae_restrict_of_ae (hn.mono fun x hx => hstrip (N x) hx))) ?_
  have h₁ : μ.real univ ≤ errorConst μ C := by
    unfold errorConst
    exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
  have h₂ : 2 * Real.sqrt (μ.real univ) * Real.sqrt C ≤ errorConst μ C :=
    le_add_of_nonneg_left (by positivity)
  rw [Real.sqrt_mul hC, ← mul_assoc, mul_add (errorConst μ C), add_mul,
    mul_assoc (errorConst μ C) η]
  exact add_le_add ((mul_le_mul_of_nonneg_left hdiscard (measureReal_nonneg (μ := μ))).trans
    (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hη measureReal_nonneg)))
    (mul_le_mul (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))
      (measureReal_mono (subset_univ _)) measureReal_nonneg
      (mul_nonneg (errorConst_pos _ _).le (Real.sqrt_nonneg _)))

/-- The uniform finite estimate gives an absolutely summable diagonal
difference in every Hilbert basis, with the same bound on the series. -/
theorem tsum_abs_sub_le (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    {S : Set (E d)} (hS : MeasurableSet S)
    (w : Multiplier) {δ C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hdiscard : σ.real Sᶜ ≤ η * σ.real univ)
    (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (hstrip : ∀ n : E d, ‖n‖ = 1 → μ.real (strip δ n) ≤ C * δ) :
    Summable (fun i => |diag σ hμ N full (basis i) - diag (σ.restrict S) hμ N w (basis i)|) ∧
      ∑' i, |diag σ hμ N full (basis i) - diag (σ.restrict S) hμ N w (basis i)| ≤
        errorConst μ C * (η + Real.sqrt δ) * σ.real univ := by
  have h := fun t => sum_abs_sub_le hμ basis t hN hn hS w hC hη hdiscard hoff hstrip
  have hs := summable_of_sum_le (fun i => abs_nonneg
    (diag σ hμ N full (basis i) - diag (σ.restrict S) hμ N w (basis i))) h
  exact ⟨hs, le_of_tendsto hs.hasSum (Eventually.of_forall h)⟩

/-! ## Identification with the boundary kernel

The sign is fixed by keeping p in the output factor and q in the
conjugated input factor. No divergence theorem is assumed here.
-/

/-- This expression is definitionally the project's `cutWall σ N w.b`.
The restriction to a retained wall is made in σ. -/
def wallKernel (σ : Measure (E d)) (N : E d → E d) (w : Multiplier) (p q : E d) : ℂ :=
  ∫ x, (⟪q - p, N x⟫ : ℂ) / (2 * Complex.I) *
    (w.b ⟪p, N x⟫ : ℂ) * (w.b ⟪q, N x⟫ : ℂ) *
    Complex.exp ((⟪q - p, x⟫ : ℂ) * Complex.I) ∂σ

omit [IsFiniteMeasure σ] in
theorem wallKernel_full (p q : E d) :
    wallKernel σ N full p q =
      ∫ x, (⟪q - p, N x⟫ : ℂ) / (2 * Complex.I) * a x (q - p) ∂σ := by
  simp [wallKernel, full, a]

/-- The defining integral converges for every p and q, without a unit
length restriction on either frequency. -/
theorem integrable_wallKernel (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) (p q : E d) :
    Integrable (fun x => (⟪q - p, N x⟫ : ℂ) / (2 * Complex.I) *
      (w.b ⟪p, N x⟫ : ℂ) * (w.b ⟪q, N x⟫ : ℂ) * a x (q - p)) σ := by
  let g := fun n : E d => (⟪q - p, n⟫ : ℂ) / (2 * Complex.I) *
    (w.b ⟪p, n⟫ : ℂ) * (w.b ⟪q, n⟫ : ℂ)
  have hg : Measurable g := by
    have hb := w.meas
    unfold g
    fun_prop
  have ha : Measurable fun x => a x (q - p) := by unfold a; fun_prop
  refine Integrable.of_bound
    ((hg.comp_aemeasurable hN).mul ha.aemeasurable).aestronglyMeasurable (‖q - p‖ / 2) ?_
  filter_upwards [hn] with x hx
  have hnorm (t : ℝ) : ‖(w.b t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.bounds t).1]
    exact (w.bounds t).2
  simp only [norm_mul, norm_a, mul_one, norm_div, Complex.norm_two, Complex.norm_I]
  refine (mul_le_of_le_one_right (by positivity) (hnorm _)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (hnorm _)).trans ?_
  rw [Complex.norm_real]
  exact div_le_div_of_nonneg_right
    ((norm_inner_le_norm _ _).trans_eq (by rw [hx, mul_one])) (by norm_num)

private theorem phase (x p q : E d) :
    a x (q - p) = a (-x) p * conj (a (-x) q) := by
  unfold a
  rw [inner_sub_left, inner_neg_right, inner_neg_right, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private def product (N : E d → E d) (w : Multiplier) (j k : Bool) (f : Lp ℂ 2 μ)
    (pq : E d × E d) (x : E d) : ℂ :=
  (conj (f pq.1) * weighted w k (N x) x pq.1) *
    conj (conj (f pq.2) * weighted w j (N x) x pq.2)

private theorem product_integral (N : E d → E d) (w : Multiplier) (j k : Bool)
    (f : Lp ℂ 2 μ) (x : E d) :
    (∫ pq, product N w j k f pq x ∂μ.prod μ) =
      star (inner ℂ f (factor hμ N w j x)) * inner ℂ f (factor hμ N w k x) := by
  unfold product factor
  rw [integral_prod_mul (fun p => conj (f p) * weighted w k (N x) x p)
        (fun q => conj (conj (f q) * weighted w j (N x) x q)),
      integral_conj, inner_vec, inner_vec, mul_comm]
  rfl

omit [IsFiniteMeasure μ] in
private theorem split_kernel (N : E d → E d) (w : Multiplier) (f : Lp ℂ 2 μ)
    (p q x : E d) :
    (product N w true false f (p, q) x - product N w false true f (p, q) x) /
      (2 * Complex.I) =
        star (f p) * ((⟪q - p, N x⟫ : ℂ) / (2 * Complex.I) *
          (w.b ⟪p, N x⟫ : ℂ) * (w.b ⟪q, N x⟫ : ℂ) * a x (q - p)) * f q := by
  rw [phase, inner_sub_left]
  simp only [product, weighted, wave, Bool.false_eq_true, ite_false, ite_true,
    Complex.star_def, map_mul, Complex.conj_conj, Complex.ofReal_sub,
    Complex.conj_ofReal, map_one]
  ring

include hμ in
/-- Joint absolute integrability for Fubini. The product of the two
density norms on the sphere copies majorizes either rank-one term. -/
private theorem integrable_product (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) (j k : Bool) (f : Lp ℂ 2 μ) :
    Integrable (Function.uncurry (product N w j k f)) ((μ.prod μ).prod σ) := by
  have hf := ((Lp.memLp f).integrable (by norm_num : 1 ≤ (2 : ENNReal))).norm
  refine ((hf.mul_prod hf).comp_fst σ).mono' ?_ ?_
  · have hm := (Lp.stronglyMeasurable f).measurable
    have hw (l : Bool) (P : (E d × E d) × E d → E d) (hP : Measurable P) :
        Measurable (fun t => conj (f (P t)) * weighted w l (hN.mk N t.2) t.2 (P t)) :=
      (continuous_star.measurable.comp (hm.comp hP)).mul
        (measurable_weighted w l (hN.measurable_mk.comp measurable_snd) measurable_snd hP)
    have hk := hw k (fun t => t.1.1) measurable_fst.fst
    have hj := hw j (fun t => t.1.2) measurable_fst.snd
    refine (hk.mul (continuous_star.measurable.comp hj)).aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hN.ae_eq_mk] with t ht
    simp only [Function.uncurry, product, ht]
    rfl
  · have hp : ∀ᵐ pq ∂μ.prod μ, ‖pq.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae hμ
    have hq : ∀ᵐ pq ∂μ.prod μ, ‖pq.2‖ = 1 := Measure.quasiMeasurePreserving_snd.ae hμ
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_fst.ae hq, Measure.quasiMeasurePreserving_snd.ae hn]
      with t hp' hq' hx
    have h₁ := norm_weighted w k (N t.2) t.2 t.1.1 hp'
    have h₂ := norm_weighted w j (N t.2) t.2 t.1.2 hq'
    rw [hx, max_self] at h₁ h₂
    simp only [Function.uncurry, product, norm_mul, Complex.norm_conj]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) h₁)
      (mul_le_of_le_one_right (norm_nonneg _) h₂) (by positivity) (norm_nonneg _)

/-- The two-frequency quadratic integrand is integrable, and Fubini gives the form. -/
theorem integrable_and_form_eq_kernel (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) (f : Lp ℂ 2 μ) :
    Integrable (fun pq => star (f pq.1) * wallKernel σ N w pq.1 pq.2 * f pq.2) (μ.prod μ) ∧
    form σ hμ N w f = ∫ p, ∫ q, star (f p) * wallKernel σ N w p q * f q ∂μ ∂μ := by
  let F := fun t : (E d × E d) × E d =>
    (product N w true false f t.1 t.2 - product N w false true f t.1 t.2) /
      (2 * Complex.I)
  have h₁ := integrable_product hμ hN hn w true false f
  have h₂ := integrable_product hμ hN hn w false true f
  have hF : Integrable F ((μ.prod μ).prod σ) := (h₁.sub h₂).div_const _
  have hc := factor_control hμ hN hn w
  have hfreq : (fun pq => ∫ x, F (pq, x) ∂σ) =ᵐ[μ.prod μ]
      fun pq => star (f pq.1) * wallKernel σ N w pq.1 pq.2 * f pq.2 := by
    refine .of_forall ?_
    rintro ⟨p, q⟩
    simp only [F, split_kernel, integral_mul_const, integral_const_mul, wallKernel, a]
  refine ⟨hF.integral_prod_left.congr hfreq, ?_⟩
  have hwall : (fun x => ∫ pq, F (pq, x) ∂μ.prod μ) =ᵐ[σ] fun x =>
      (star (inner ℂ f (factor hμ N w true x)) * inner ℂ f (factor hμ N w false x) -
       star (inner ℂ f (factor hμ N w false x)) * inner ℂ f (factor hμ N w true x)) /
         (2 * Complex.I) := by
    filter_upwards [h₁.prod_left_ae, h₂.prod_left_ae] with x hx hy
    simp only [F, Function.uncurry] at hx hy ⊢
    rw [integral_div, integral_sub hx hy, product_integral hμ, product_integral hμ]
  calc
    _ = ∫ x, ∫ pq, F (pq, x) ∂μ.prod μ ∂σ := by
      rw [integral_congr_ae hwall, integral_div,
        integral_sub ((hc true).integrable (hc false) f) ((hc false).integrable (hc true) f)]
      rfl
    _ = ∫ t, F t ∂(μ.prod μ).prod σ := (integral_prod_symm _ hF).symm
    _ = ∫ pq, star (f pq.1) * wallKernel σ N w pq.1 pq.2 * f pq.2 ∂μ.prod μ :=
      (integral_prod _ hF).trans (integral_congr_ae hfreq)
    _ = _ := integral_prod _ (hF.integral_prod_left.congr hfreq)

/-- Fubini for the full complex form. The right side uses precisely the
order of integration of the plane-wave quadratic form. -/
theorem form_eq_kernel (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) (f : Lp ℂ 2 μ) :
    form σ hμ N w f = ∫ p, ∫ q, star (f p) * wallKernel σ N w p q * f q ∂μ ∂μ :=
  (integrable_and_form_eq_kernel hμ hN hn w f).2

/-- An operator with the indicated integral action has exactly this
complex quadratic form. Only its action on the test vector is needed. -/
theorem form_eq_inner (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) (f g : Lp ℂ 2 μ)
    (hg : ∀ᵐ p ∂μ, g p = ∫ q, wallKernel σ N w p q * f q ∂μ) :
    form σ hμ N w f = inner ℂ f g := by
  rw [form_eq_kernel hμ hN hn, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg] with p hp
  rw [RCLike.inner_apply', hp, ← integral_const_mul]
  simp [mul_assoc]

/-- Transfer an eigenvalue identity for an ambient kernel K to the wall
diagonal. The separate boundary identity is only needed on the sphere. -/
theorem diag_full_eq (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (K : E d → E d → ℂ)
    (hwall : ∀ p q, ‖p‖ = 1 → ‖q‖ = 1 → K p q = wallKernel σ N full p q)
    (f : Lp ℂ 2 μ) {e : ℝ}
    (he : (∫ p, ∫ q, star (f p) * K p q * f q ∂μ ∂μ) = (e : ℂ)) :
    diag σ hμ N full f = e := by
  have h : form σ hμ N full f = (e : ℂ) := by
    rw [form_eq_kernel hμ hN hn, ← he]
    apply integral_congr_ae
    filter_upwards [hμ] with p hp
    apply integral_congr_ae
    filter_upwards [hμ] with q hq
    rw [hwall p q hp hq]
  rw [diag, h, Complex.ofReal_re]

/-! ## From the two sphere-to-wall bounds to a positive test

These results separate the Schur estimates for the retained wall
from the trace estimate. The latter requires no such estimates.
-/

/-- The positive-phase transform in Section 3 is the conjugate of
our coefficient since the complex inner product is linear on the right. -/
theorem conj_inner_factor (N : E d → E d) (w : Multiplier) (j : Bool)
    (f : Lp ℂ 2 μ) (x : E d) :
    conj (inner ℂ f (factor hμ N w j x)) =
      ∫ p, (w.b ⟪p, N x⟫ : ℂ) * (if j then (⟪p, N x⟫ : ℂ) else 1) *
        a x p * f p ∂μ := by
  rw [factor, inner_vec, ← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  have ha : conj (a (-x) p) = a x p := by
    unfold a
    rw [← Complex.exp_conj, inner_neg_right, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, neg_mul_neg]
  cases j <;> simp only [weighted, wave, map_mul, Complex.conj_conj,
    Complex.conj_ofReal, ha, Bool.false_eq_true, ite_false, ite_true, map_one] <;> ring

omit [IsFiniteMeasure μ] in
theorem Control.integrable_sq (hv : Control σ V A) (f : Lp ℂ 2 μ) :
    Integrable (fun x => ‖inner ℂ f (V x)‖ ^ 2) σ := by
  simpa only [norm_mul, norm_star, pow_two] using (hv.integrable hv f).norm

/-- The two squared norm bounds, for amplitudes b and t b respectively,
imply the same upper bound on the truncated diagonal. -/
theorem abs_diag_le_of_energy (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (w : Multiplier) (f : Lp ℂ 2 μ) {M : ℝ}
    (henergy : ∀ j : Bool, (∫ x, ‖inner ℂ f (factor hμ N w j x)‖ ^ 2 ∂σ) ≤ M) :
    |diag σ hμ N w f| ≤ M := by
  have hc := factor_control hμ hN hn w
  have hi := (hc true).integrable (hc false) f
  have ha := (hc true).integrable_sq f
  have hb := (hc false).integrable_sq f
  rw [diag_eq_im]
  refine (Complex.abs_im_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  calc
    _ ≤ ∫ x, (‖inner ℂ f (factor hμ N w true x)‖ ^ 2 +
          ‖inner ℂ f (factor hμ N w false x)‖ ^ 2) / 2 ∂σ := by
      refine integral_mono_ae hi.norm ((ha.add hb).div_const _) ?_
      refine .of_forall fun x => ?_
      simp only [norm_mul, norm_star]
      nlinarith only [sq_nonneg (‖inner ℂ f (factor hμ N w true x)‖ -
        ‖inner ℂ f (factor hμ N w false x)‖)]
    _ ≤ M := by
      rw [integral_div, integral_add ha hb]
      linarith only [henergy true, henergy false]

/-- Integration interface in the shape of `Gap.Truncated`.

* `hwall` identifies the original kernel on the sphere, e.g. by Gauss–Green.
* `he` evaluates its quadratic form on the basis, as in `Resolution.form_basis`.
* `henergy` supplies only the two squared transform bounds on the retained wall.

The restriction loss, cutoff loss and all integrability estimates are proved above. -/
theorem truncated_of_energy (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    {S : Set (E d)} (hS : MeasurableSet S)
    (w : Multiplier) {δ C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hdiscard : σ.real Sᶜ ≤ η * σ.real univ)
    (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (hstrip : ∀ n : E d, ‖n‖ = 1 → μ.real (strip δ n) ≤ C * δ)
    (K : E d → E d → ℂ)
    (hwall : ∀ p q, ‖p‖ = 1 → ‖q‖ = 1 → K p q = wallKernel σ N full p q)
    {e : ℕ → ℝ} (he : ∀ i, (∫ p, ∫ q, star (basis i p) * K p q * basis i q ∂μ ∂μ) =
      (e i : ℂ))
    {M : ℝ} (henergy : ∀ i (j : Bool),
      (∫ x in S, ‖inner ℂ (basis i) (factor hμ N w j x)‖ ^ 2 ∂σ) ≤ M) :
    ∃ a : ℕ → ℝ, (∀ i, a i ≤ M) ∧ ∀ s : Finset ℕ,
      ∑ i ∈ s, |e i - a i| ≤ errorConst μ C * (η + Real.sqrt δ) * σ.real univ := by
  refine ⟨fun i => diag (σ.restrict S) hμ N w (basis i), ?_, ?_⟩
  · intro i
    exact (le_abs_self _).trans
      (abs_diag_le_of_energy hμ hN.restrict (ae_restrict_of_ae hn) w (basis i) (henergy i))
  · intro t
    have horig (i : ℕ) := diag_full_eq hμ hN hn K hwall (basis i) (he i)
    have h := sum_abs_sub_le hμ basis t hN hn hS w hC hη hdiscard hoff hstrip
    simp_rw [horig] at h
    exact h

include hμ in
/-- Integration interface in the shape of `Gap.Truncated`.

* `hdiscard` is the measure inequality of `Boundary.Pieces.discard`.
* `hwall` identifies the original kernel on the sphere, as in `GaussGreen.kernel_eq`.
* `he` evaluates its quadratic form on the basis, as in `Resolution.form_basis`.
* `hT` and `hact` supply the retained operator norm bound and kernel action.

The restriction loss, cutoff loss and all integrability estimates are proved above. -/
theorem truncated_of_action (hN : AEMeasurable N σ) (hn : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    {S : Set (E d)} (hS : MeasurableSet S)
    (w : Multiplier) {δ C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hdiscard : σ Sᶜ ≤ ENNReal.ofReal η * σ univ)
    (hoff : ∀ t, 2 * δ ≤ |t| → w.b t = 1)
    (hstrip : ∀ n : E d, ‖n‖ = 1 → μ.real (strip δ n) ≤ C * δ)
    (K : E d → E d → ℂ)
    (hwall : ∀ p q, ‖p‖ = 1 → ‖q‖ = 1 → K p q = wallKernel σ N full p q)
    {e : ℕ → ℝ} (he : ∀ i, (∫ p, ∫ q, star (basis i p) * K p q * basis i q ∂μ ∂μ) =
      (e i : ℂ))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {M : ℝ} (hT : ‖T‖ ≤ M)
    (hact : ∀ f, ∀ᵐ p ∂μ, T f p = ∫ q, wallKernel (σ.restrict S) N w p q * f q ∂μ) :
    ∃ a : ℕ → ℝ, (∀ i, a i ≤ M) ∧ ∀ s : Finset ℕ,
      ∑ i ∈ s, |e i - a i| ≤ errorConst μ C * (η + Real.sqrt δ) * σ.real univ := by
  have hmass : σ.real Sᶜ ≤ η * σ.real univ := by
    simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] using
      ENNReal.toReal_mono (by finiteness) hdiscard
  refine ⟨fun i => diag (σ.restrict S) hμ N w (basis i), ?_, ?_⟩
  · intro i
    change diag (σ.restrict S) hμ N w (basis i) ≤ M
    rw [diag, form_eq_inner hμ hN.restrict (ae_restrict_of_ae hn) w _ _ (hact (basis i))]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [basis.orthonormal.1 i, one_mul]
    exact (T.le_opNorm (basis i)).trans (by rw [basis.orthonormal.1 i, mul_one]; exact hT)
  · intro t
    have horig (i : ℕ) := diag_full_eq hμ hN hn K hwall (basis i) (he i)
    have h := sum_abs_sub_le hμ basis t hN hn hS w hC hη hmass hoff hstrip
    simp_rw [horig] at h
    exact h

end
end WallCut
end Gap
