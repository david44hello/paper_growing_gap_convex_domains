-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Orbit

/-! # Uniform nonstationary phase along a finite frame

The input from the motions is an integration by parts identity for each field.
All derivatives below act only in the integration variable. The parameter still
enters the smooth amplitudes and the compact bound at order zero.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace Gap
namespace Orbit

variable {X P ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P] {μ : Measure X}

/-- Differentiate a slice in a frame direction, retaining joint smoothness. -/
private theorem smooth_diff_slice {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Frame μ ι) (i : ι) {f : P × X → Y} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u : P × X => diff F i (fun x => f (u.1, x)) u.2) := by
  exact ContDiff.fderiv_apply (f := fun (u : P × X) x => f (u.1, x))
    (hf.comp₂ contDiff_fst.fst contDiff_snd) contDiff_snd
    ((F.vf_smooth i).comp contDiff_snd) (by simp)

private noncomputable def wave (R : ℝ) (φ : X → ℝ) (x : X) : ℂ :=
  Complex.exp ((↑(R * φ x) : ℂ) * Complex.I)

omit [MeasurableSpace X] in
private theorem smooth_wave (R : ℝ) {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (wave R φ) := by
  have h : ContDiff ℝ ∞ (fun x => (↑(R * φ x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ)
  exact (h.mul contDiff_const).cexp

private theorem diff_wave (F : Frame μ ι) (i : ι) (R : ℝ) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : X) :
    diff F i (wave R φ) x =
      wave R φ x * (Complex.I * (↑(R * diff F i φ x) : ℂ)) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x
    (((hφ.differentiable (by simp)) x).hasFDerivAt.const_mul R)
  have he := (h.mul_const Complex.I).cexp
  exact congrArg (fun L : X →L[ℝ] ℂ => L (F.vf i x)) he.fderiv

section Transfer

variable [Fintype ι]

private noncomputable def energy (F : Frame μ ι) (φ : X → ℝ) (x : X) : ℝ :=
  ∑ i, (diff F i φ x) ^ 2

/-- The correction vanishes at and above the threshold and is positive below it.
Since the energy is nonnegative, a positive threshold gives a positive denominator. -/
private noncomputable def weight (F : Frame μ ι) (η : ℝ) (φ : X → ℝ) (i : ι) (x : X) : ℝ :=
  diff F i φ x * (energy F φ x + Real.smoothTransition (η - energy F φ x))⁻¹

private theorem smooth_weight (F : Frame μ ι) {η : ℝ} (hη : 0 < η)
    {φ : P × X → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ι) :
    ContDiff ℝ ∞ (fun u : P × X => weight F η (fun x => φ (u.1, x)) i u.2) := by
  let E := fun u : P × X => energy F (fun x => φ (u.1, x)) u.2
  have hE : ContDiff ℝ ∞ E :=
    ContDiff.sum (fun j _ => (smooth_diff_slice F j hφ).pow 2)
  have hpos (u : P × X) : 0 < E u + Real.smoothTransition (η - E u) := by
    by_cases h : η ≤ E u
    · exact add_pos_of_pos_of_nonneg (hη.trans_le h) (Real.smoothTransition.nonneg _)
    · have h0 : 0 ≤ E u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact add_pos_of_nonneg_of_pos h0
        (Real.smoothTransition.pos_of_pos (sub_pos.mpr (lt_of_not_ge h)))
  have hd : ContDiff ℝ ∞ (fun u => E u + Real.smoothTransition (η - E u)) :=
    hE.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub hE))
  exact (smooth_diff_slice F i hφ).mul (hd.inv fun u => (hpos u).ne')

private theorem weight_identity (F : Frame μ ι) {η : ℝ} (hη : 0 < η)
    (φ : X → ℝ) (x : X) (hx : η ≤ energy F φ x) :
    ∑ i, weight F η φ i x * diff F i φ x = 1 := by
  have h0 := (hη.trans_le hx).ne'
  calc
    _ = ∑ i, (diff F i φ x) ^ 2 * (energy F φ x)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weight, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), add_zero]
      ring
    _ = 1 := by
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ h0

private noncomputable def weighted (F : Frame μ ι) (η : ℝ) (a : X → ℂ) (φ : X → ℝ)
    (i : ι) (x : X) : ℂ :=
  (weight F η φ i x : ℂ) * a x

/-- Amplitude after one integration by parts, independent of frequency. -/
private noncomputable def transfer (F : Frame μ ι) (η : ℝ) (a : X → ℂ) (φ : X → ℝ)
    (x : X) : ℂ :=
  ∑ i, diff F i (weighted F η a φ i) x

private theorem smooth_weighted (F : Frame μ ι) {η : ℝ} (hη : 0 < η)
    {a : P × X → ℂ} {φ : P × X → ℝ} (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (i : ι) :
    ContDiff ℝ ∞ (fun u : P × X =>
      weighted F η (fun x => a (u.1, x)) (fun x => φ (u.1, x)) i u.2) :=
  (Complex.ofRealCLM.contDiff.comp (smooth_weight F hη hφ i)).mul ha

private theorem smooth_transfer (F : Frame μ ι) {η : ℝ} (hη : 0 < η)
    {a : P × X → ℂ} {φ : P × X → ℝ} (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun u : P × X =>
      transfer F η (fun x => a (u.1, x)) (fun x => φ (u.1, x)) u.2) :=
  ContDiff.sum fun i _ => smooth_diff_slice F i (smooth_weighted F hη ha hφ i)

/-- At a fixed parameter, differentiation cannot spread the amplitude outside
its closed support. This passes the original lower bound to every iterate. -/
private theorem tsupport_transfer (F : Frame μ ι) (η : ℝ) (a : X → ℂ) (φ : X → ℝ) :
    tsupport (transfer F η a φ) ⊆ tsupport a := by
  refine closure_minimal ?_ (isClosed_tsupport a)
  intro x hx
  by_contra h
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  have hi : x ∉ tsupport (weighted F η a φ i) :=
    fun hi => h (tsupport_mul_subset_right (f := fun y => (weight F η φ i y : ℂ)) (g := a) hi)
  rw [diff, fderiv_of_notMem_tsupport ℝ hi]
  rfl

/-- On `S` the weighted derivatives recover the oscillatory integrand times
`R * I`. Where the amplitude vanishes the identity holds automatically. -/
private theorem weighted_wave (F : Frame μ ι) {η : ℝ} (hη : 0 < η)
    {S : Set X} {a : X → ℂ} {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hr : regular F S η a φ) (R : ℝ) {x : X} (hx : x ∈ S) :
    ∑ i, weighted F η a φ i x * diff F i (wave R φ) x =
      (R : ℂ) * Complex.I * (a x * wave R φ x) := by
  by_cases hz : a x = 0
  · simp [weighted, hz]
  have he := hr x hx (subset_closure (show x ∈ Function.support a from hz))
  have hw := congrArg Complex.ofReal (weight_identity F hη φ x he)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] at hw
  calc
    _ = (∑ i, (weight F η φ i x : ℂ) * Complex.ofReal (diff F i φ x)) *
        ((R : ℂ) * Complex.I * (a x * wave R φ x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [weighted, diff_wave F i R hφ, Complex.ofReal_mul]
      ring
    _ = _ := by rw [hw, one_mul]

variable [BorelSpace X] [IsFiniteMeasure μ]

/-- Compactness of the full-measure set gives integrability of each term,
allowing the input integration by parts formula to be summed. -/
private theorem sum_parts (F : Frame μ ι) {S : Set X} (hs : IsCompact S)
    (hm : ∀ᵐ x ∂μ, x ∈ S)
    (hparts : ∀ (i : ι) {f g : X → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∫ x, f x * diff F i g x ∂μ) = -(∫ x, diff F i f x * g x ∂μ))
    {f : ι → X → ℂ} {g : X → ℂ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ContDiff ℝ ∞ g) :
    (∫ x, ∑ i, f i x * diff F i g x ∂μ) =
      -(∫ x, (∑ i, diff F i (f i) x) * g x ∂μ) := by
  have hint {u : X → ℂ} (hu : Continuous u) : Integrable u μ := by
    simpa only [Measure.restrict_eq_self_of_ae_mem hm] using
      (hu.continuousOn.integrableOn_compact (μ := μ) hs).integrable
  have hc (i : ι) {u : X → ℂ} (hu : ContDiff ℝ ∞ u) : Continuous (diff F i u) :=
    (hu.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk (F.vf_smooth i).continuous)
  have hl (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun x => f i x * diff F i g x) μ :=
    hint ((hf i).continuous.mul (hc i hg))
  have hr (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun x => diff F i (f i) x * g x) μ :=
    hint ((hc i (hf i)).mul hg.continuous)
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ hl, integral_finsetSum _ hr, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hparts i (hf i) hg

/-- A single transfer of derivatives gives an exact factor of the frequency
in the norm. Regularity is required only on the original slice support in S. -/
private theorem norm_transfer (F : Frame μ ι) {S : Set X} (hs : IsCompact S)
    (hm : ∀ᵐ x ∂μ, x ∈ S)
    (hparts : ∀ (i : ι) {f g : X → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∫ x, f x * diff F i g x ∂μ) = -(∫ x, diff F i f x * g x ∂μ))
    {η : ℝ} (hη : 0 < η) {a : X → ℂ} {φ : X → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (weighted F η a φ i)) (hφ : ContDiff ℝ ∞ φ)
    (hr : regular F S η a φ) (R : ℝ) (hR : 0 < R) :
    R * ‖∫ x, a x * wave R φ x ∂μ‖ =
      ‖∫ x, transfer F η a φ x * wave R φ x ∂μ‖ := by
  have h : (R : ℂ) * Complex.I * (∫ x, a x * wave R φ x ∂μ) =
      -(∫ x, transfer F η a φ x * wave R φ x ∂μ) := by
    rw [← integral_const_mul]
    refine Eq.trans ?_ (sum_parts F hs hm hparts hf (smooth_wave R hφ))
    apply integral_congr_ae
    filter_upwards [hm] with x hx
    exact (weighted_wave F hη hφ hr R hx).symm
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    Complex.norm_I, mul_one, norm_neg] using congrArg norm h

end Transfer

variable [BorelSpace X] [IsFiniteMeasure μ]

/-- Uniform rapid decay for the nonstationary parameters of a smooth family.

The two compact sets control the amplitude at order zero, and `hm` allows
all integral identities to be checked on `S`. The frame supplies the smooth
directions. Its integration by parts law is the separate input `hparts`.
The constant may depend on the order and positive threshold but works for
every parameter in `K` satisfying `regular` at that threshold. -/
theorem uniform_of_ibp [Fintype ι] (F : Frame μ ι) {S : Set X} (hs : IsCompact S)
    (hm : ∀ᵐ x ∂μ, x ∈ S) {K : Set P} (hk : IsCompact K)
    {a : P × X → ℂ} {φ : P × X → ℝ} (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hparts : ∀ (i : ι) {f g : X → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∫ x, f x * diff F i g x ∂μ) = -(∫ x, diff F i f x * g x ∂μ)) :
    uniform F S K a φ := by
  intro m η hη
  induction m generalizing a with
  | zero =>
    obtain ⟨B, hB⟩ := (hk.prod hs).exists_bound_of_continuousOn ha.continuous.continuousOn
    refine ⟨max B 0 * μ.real univ, mul_nonneg (le_max_right _ _) measureReal_nonneg, ?_⟩
    intro p hp _ R _
    rw [pow_zero, mul_one]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hm] with x hx
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hB (p, x) ⟨hp, hx⟩).trans (le_max_left _ _)
  | succ m ih =>
    obtain ⟨C, hC, hbound⟩ := ih (smooth_transfer F hη ha hφ)
    refine ⟨C, hC, ?_⟩
    intro p hp hr R hR
    have hR' : 0 < R := zero_lt_one.trans_le hR
    have hw (i : ι) :
        ContDiff ℝ ∞ (weighted F η (fun x => a (p, x)) (fun x => φ (p, x)) i) :=
      (smooth_weighted F hη ha hφ i).comp₂ contDiff_const contDiff_id
    have he := norm_transfer F hs hm hparts hη hw
      (hφ.comp₂ contDiff_const contDiff_id) hr R hR'
    have hr' : regular F S η (transfer F η (fun x => a (p, x)) (fun x => φ (p, x)))
        (fun x => φ (p, x)) :=
      fun x hx h => hr x hx (tsupport_transfer F η _ _ h)
    rw [pow_succ, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hR', mul_comm]
    exact he.le.trans (hbound p hp hr' R hR)

end Orbit
end Gap
