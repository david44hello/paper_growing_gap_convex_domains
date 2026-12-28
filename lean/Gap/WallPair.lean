-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis
public import Gap.Reflection
public import Gap.Testing

/-!
# The wall-volume identity (4.1)

The wall measure `σ` may already include restriction to a piece of the
boundary. We use a finite measure and a measurable, almost everywhere
unit normal. The volume kernel uses the opposite order of the directions.
We integrate in the two pairs of variables `(p,q)` and `(x,y)`, and set
`z = x - y` after exchanging the pairs. All phases have modulus one.

This is an identity of kernel integrals. Identifying a kernel pairing
with an operator trace, or the uncut wall with the volume kernel, is separate.
-/

@[expose] public section

namespace Gap

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ} {U : Set (Space d)} {μ σ : Measure (Space d)}
  {N : Space d → Space d} {w b : ℝ → ℝ}

/-- Boundary formula with a cutoff in each directional normal component.
Use a restricted measure for the paper's subset S. -/
def cutWall (σ : Measure (Space d)) (N : Space d → Space d) (b : ℝ → ℝ)
    (p q : Space d) : ℂ :=
  ∫ x, (⟪q - p, N x⟫ : ℂ) / (2 * Complex.I) *
    (b ⟪p, N x⟫ : ℂ) * (b ⟪q, N x⟫ : ℂ) *
    Complex.exp ((⟪q - p, x⟫ : ℂ) * Complex.I) ∂σ

/-- The defining wall integral converges at every pair of directions,
including directions off the sphere. The bound may depend on p and q. -/
theorem integrable_cutWall_integrand [IsFiniteMeasure σ]
    (hN : AEMeasurable N σ) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hb : Continuous b) (p q : Space d) :
    Integrable (fun x => (⟪q - p, N x⟫ : ℂ) / (2 * Complex.I) *
      (b ⟪p, N x⟫ : ℂ) * (b ⟪q, N x⟫ : ℂ) *
      Complex.exp ((⟪q - p, x⟫ : ℂ) * Complex.I)) σ := by
  let a := fun n : Space d => (⟪q - p, n⟫ : ℂ) / (2 * Complex.I) *
    (b ⟪p, n⟫ : ℂ) * (b ⟪q, n⟫ : ℂ)
  have ha : Continuous a := by unfold a; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn
    ha.continuousOn
  have he : Continuous (fun x => Complex.exp ((⟪q - p, x⟫ : ℂ) * Complex.I)) := by fun_prop
  refine Integrable.of_bound
    ((ha.measurable.comp_aemeasurable hN).mul he.aemeasurable).aestronglyMeasurable C ?_
  filter_upwards [hunit] with x hx
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hC (N x) (by simpa using hx)

private def wallWave (w b : ℝ → ℝ) (n z p q : Space d) : ℂ :=
  (pairingAmplitude w b n p q : ℂ) * (-Complex.I) *
    Complex.exp ((⟪q - p, z⟫ : ℂ) * Complex.I)

/-- The two phases combine with the minus sign from K(q,p). The factor
`1 - ⟪q,p⟫` gives the second half in the coefficient `1/(4i)`. -/
private theorem wallWave_factor (w b : ℝ → ℝ) (n x y p q : Space d)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    wallWave w b n (x - y) p q =
      (w ‖q - p‖ : ℂ) * ((⟪q - p, n⟫ : ℂ) / (2 * Complex.I) *
        (b ⟪p, n⟫ : ℂ) * (b ⟪q, n⟫ : ℂ) *
        Complex.exp ((⟪q - p, x⟫ : ℂ) * Complex.I)) *
      (((1 - ⟪q, p⟫ : ℝ) : ℂ) * Complex.exp ((⟪p - q, y⟫ : ℂ) * Complex.I)) := by
  have hphase : (⟪q - p, x - y⟫ : ℂ) * Complex.I =
      (⟪q - p, x⟫ : ℂ) * Complex.I + (⟪p - q, y⟫ : ℂ) * Complex.I := by
    rw [inner_sub_right, ← neg_sub q p, inner_neg_left]
    push_cast
    ring
  have hchord : ‖q - p‖ ^ 2 = 2 * (1 - ⟪q, p⟫) := by
    rw [norm_sub_sq_real, hp, hq]
    ring
  simp only [wallWave, pairingAmplitude, pairingFieldAmplitude, hphase, Complex.exp_add, hchord]
  push_cast
  rw [div_eq_mul_inv _ (2 * Complex.I), mul_inv, Complex.inv_I]
  ring

private theorem integral_wallWave_space (U : Set (Space d)) (σ : Measure (Space d))
    (N : Space d → Space d) (w b : ℝ → ℝ) (p q : Space d)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (∫ x, ∫ y in U, wallWave w b (N x) (x - y) p q ∂volume ∂σ) =
      (w ‖q - p‖ : ℂ) * cutWall σ N b p q * kernel U q p := by
  simp_rw [wallWave_factor w b _ _ _ p q hp hq, integral_const_mul]
  rw [integral_mul_const, integral_const_mul]
  rfl

private theorem wallWave_re (w b : ℝ → ℝ) (n z p q : Space d) :
    (wallWave w b n z p q).re = pairingIntegrand w b n z p q := by
  simp [wallWave, pairingIntegrand, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_im]

private theorem wallWave_im (w b : ℝ → ℝ) (n z p q : Space d) :
    (wallWave w b n z p q).im = -(pairingAmplitude w b n p q * Real.cos ⟪q - p, z⟫) := by
  simp [wallWave, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re]

private theorem ae_pair_sphere (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : Space d) 1) :
    ∀ᵐ a ∂μ.prod μ, a.1 ∈ Metric.sphere (0 : Space d) 1 ∧
      a.2 ∈ Metric.sphere (0 : Space d) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae hs).and (Measure.quasiMeasurePreserving_snd.ae hs)

variable [IsFiniteMeasure μ] [IsFiniteMeasure σ]

/-- For fixed normal and displacement, the imaginary part is the negative
cosine integral. Its cancellation uses only interchange of the directions. -/
private theorem integral_wallWave_directions
    (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : Space d) 1)
    (hw : Continuous w) (hb : Continuous b) (n z : Space d)
    (hf : Integrable (fun a : Space d × Space d => wallWave w b n z a.1 a.2) (μ.prod μ)) :
    (∫ a, wallWave w b n z a.1 a.2 ∂μ.prod μ) = (pairingKernel μ w b n z : ℂ) := by
  rw [← integral_re_add_im hf, integral_prod _ hf.re, integral_prod _ hf.im]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, wallWave_re, wallWave_im,
    integral_neg, pairingKernel_cosine_eq_zero hs hw hb, neg_zero, RCLike.ofReal_zero,
    zero_mul, add_zero, pairingKernel]
  rfl

private def wallProduct (N : Space d → Space d) (w b : ℝ → ℝ)
    (t : (Space d × Space d) × (Space d × Space d)) : ℂ :=
  wallWave w b (N t.2.1) (t.2.1 - t.2.2) t.1.1 t.1.2

/-- The bound is independent of the wall and volume points. Only the
amplitude on the compact product of three unit spheres needs a bound. -/
private theorem integrable_wallProduct {ν : Measure (Space d)} [IsFiniteMeasure ν]
    (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : Space d) 1)
    (hN : AEMeasurable N σ) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hw : Continuous w) (hb : Continuous b) :
    Integrable (wallProduct N w b) ((μ.prod μ).prod (σ.prod ν)) := by
  have hc := isCompact_sphere (0 : Space d) 1
  have ha : Continuous (fun r : Space d × Space d × Space d =>
      pairingAmplitude w b r.1 r.2.1 r.2.2) := by
    simp only [pairingAmplitude, pairingFieldAmplitude]
    fun_prop
  obtain ⟨C, hC⟩ := (hc.prod (hc.prod hc)).exists_bound_of_continuousOn ha.continuousOn
  have hx : QuasiMeasurePreserving (fun t => t.2.1)
      ((μ.prod μ).prod (σ.prod ν)) σ :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
  refine Integrable.of_bound ?_ C ?_
  · have hf : Continuous (fun r : (Space d × Space d) × (Space d × Space d) =>
        wallWave w b r.1.1 r.1.2 r.2.1 r.2.2) := by
      simp only [wallWave, pairingAmplitude, pairingFieldAmplitude]
      fun_prop
    exact (hf.measurable.comp_aemeasurable
      (((hN.comp_quasiMeasurePreserving hx).prodMk
        (measurable_snd.fst.sub measurable_snd.snd).aemeasurable).prodMk
          measurable_fst.aemeasurable)).aestronglyMeasurable
  · filter_upwards [hx.ae hunit, Measure.quasiMeasurePreserving_fst.ae (ae_pair_sphere hs)]
      with t hn hpq
    simp only [wallProduct, wallWave, norm_mul, Complex.norm_real, norm_neg, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hC (N t.2.1, t.1) ⟨by simpa using hn, hpq⟩

/-- Substitution in the volume variable alone. Haar invariance under
translation and negation gives the change from y to z = x - y. -/
private theorem wall_substitution (hU : MeasurableSet U) (x : Space d) (f : Space d → ℝ) :
    (∫ y in U, f (x - y)) = ∫ z, f z * U.indicator (fun _ => (1 : ℝ)) (x - z) := by
  rw [← integral_indicator hU, ← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : x - z ∈ U <;> simp [hz]

/-- Fubini before the displacement substitution. Both resulting integrands
are integrable on their respective product spaces. The direction measure
can be any finite measure carried by the unit sphere. -/
theorem cutWall_pairing_fubini
    (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : Space d) 1)
    (hvol : volume U ≠ ⊤) (hN : AEMeasurable N σ) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hw : Continuous w) (hb : Continuous b) :
    Integrable (fun a : Space d × Space d =>
      (w ‖a.2 - a.1‖ : ℂ) * cutWall σ N b a.1 a.2 * kernel U a.2 a.1) (μ.prod μ) ∧
    Integrable (fun t : Space d × Space d =>
      pairingKernel μ w b (N t.1) (t.1 - t.2)) (σ.prod (volume.restrict U)) ∧
    (∫ p, ∫ q, (w ‖q - p‖ : ℂ) * cutWall σ N b p q * kernel U q p ∂μ ∂μ) =
      ((∫ x, ∫ y in U, pairingKernel μ w b (N x) (x - y) ∂volume ∂σ : ℝ) : ℂ) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hvol
  let ν := (volume : Measure (Space d)).restrict U
  let F := wallProduct N w b
  let A := fun a : Space d × Space d =>
    (w ‖a.2 - a.1‖ : ℂ) * cutWall σ N b a.1 a.2 * kernel U a.2 a.1
  let B := fun t : Space d × Space d => pairingKernel μ w b (N t.1) (t.1 - t.2)
  have hf : Integrable F ((μ.prod μ).prod (σ.prod ν)) :=
    integrable_wallProduct hs hN hunit hw hb
  have ha : (fun a => ∫ t, F (a, t) ∂σ.prod ν) =ᵐ[μ.prod μ] A := by
    filter_upwards [hf.prod_right_ae, ae_pair_sphere hs] with a hi hpq
    rw [integral_prod _ hi]
    exact integral_wallWave_space U σ N w b a.1 a.2
      (by simpa using hpq.1) (by simpa using hpq.2)
  have hc : (fun t => ∫ a, F (a, t) ∂μ.prod μ) =ᵐ[σ.prod ν] fun t => (B t : ℂ) := by
    filter_upwards [hf.prod_left_ae] with t hi
    exact integral_wallWave_directions hs hw hb (N t.1) (t.1 - t.2) hi
  have hA := hf.integral_prod_left.congr ha
  have hB : Integrable B (σ.prod ν) := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
      (hf.integral_prod_right.congr hc).re
  refine ⟨hA, hB, ?_⟩
  calc
    _ = ∫ a, A a ∂μ.prod μ := (integral_prod _ hA).symm
    _ = ∫ s, F s ∂(μ.prod μ).prod (σ.prod ν) :=
      (integral_congr_ae ha.symm).trans (integral_prod _ hf).symm
    _ = ∫ t, (B t : ℂ) ∂σ.prod ν :=
      (integral_prod_symm _ hf).trans (integral_congr_ae hc)
    _ = ((∫ t, B t ∂σ.prod ν : ℝ) : ℂ) := integral_complex_ofReal
    _ = _ := by rw [integral_prod _ hB]

/-- Absolute integrability in the wall and displacement variables in (4.1).
Transport the finite-volume bound by the measure-preserving involution
`(x,z) ↦ (x,x-z)`. This needs no decay estimate on the scalar kernel. -/
theorem integrable_wall_volume_pairing
    (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : Space d) 1)
    (hU : MeasurableSet U) (hvol : volume U ≠ ⊤)
    (hN : AEMeasurable N σ) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hw : Continuous w) (hb : Continuous b) :
    Integrable (fun t : Space d × Space d => pairingKernel μ w b (N t.1) t.2 *
      U.indicator (fun _ => (1 : ℝ)) (t.1 - t.2)) (σ.prod volume) := by
  let f := fun t : Space d × Space d => pairingKernel μ w b (N t.1) (t.1 - t.2)
  have hi : Integrable ((Set.univ ×ˢ U).indicator f) (σ.prod volume) := by
    rw [integrable_indicator_iff (MeasurableSet.univ.prod hU), IntegrableOn,
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact (cutWall_pairing_fubini hs hvol hN hunit hw hb).2.1
  have hm : MeasurePreserving (fun t : Space d × Space d => (t.1, t.1 - t.2))
      (σ.prod volume) (σ.prod volume) :=
    (MeasurePreserving.id σ).skew_product (g := fun x z => x - z) measurable_sub
      (Filter.Eventually.of_forall fun x => (volume.measurePreserving_sub_left x).map_eq)
  refine (hm.integrable_comp_of_integrable hi).congr ?_
  filter_upwards with t
  by_cases ht : t.1 - t.2 ∈ U <;> simp [f, ht]

/-- The complex pairing is real. A measurable set of finite volume suffices,
and the normal need only be measurable and unit almost everywhere for σ.
No parity, support or decay assumptions on the profiles are needed. -/
theorem wall_volume_pairing_complex
    (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : Space d) 1)
    (hU : MeasurableSet U) (hvol : volume U ≠ ⊤)
    (hN : AEMeasurable N σ) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hw : Continuous w) (hb : Continuous b) :
    (∫ p, ∫ q, (w ‖q - p‖ : ℂ) * cutWall σ N b p q * kernel U q p ∂μ ∂μ) =
      ((∫ x, ∫ z, pairingKernel μ w b (N x) z *
        U.indicator (fun _ => (1 : ℝ)) (x - z) ∂volume ∂σ : ℝ) : ℂ) := by
  rw [(cutWall_pairing_fubini hs hvol hN hunit hw hb).2.2]
  exact congrArg Complex.ofReal (integral_congr_ae (Filter.Eventually.of_forall fun x =>
    wall_substitution hU x (pairingKernel μ w b (N x))))

/-- Equation (4.1) on Euclidean space with polar surface measure. The left
side is the integral of B(p,q) K(q,p). The wall is encoded by σ and N. -/
theorem wall_volume_pairing
    (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (hN : Measurable N) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hw : Continuous w) (hb : Continuous b) :
    (∫ p, ∫ q, (w ‖q - p‖ : ℂ) * cutWall σ N b p q * kernel U q p
      ∂pairingSphereMeasure (Space d) ∂pairingSphereMeasure (Space d)).re =
      ∫ x, ∫ z, pairingKernel (pairingSphereMeasure (Space d)) w b (N x) z *
        U.indicator (fun _ => (1 : ℝ)) (x - z) ∂volume ∂σ := by
  rw [wall_volume_pairing_complex ae_mem_pairingSphereMeasure hU.measurableSet
    hbounded.measure_lt_top.ne hN.aemeasurable hunit hw hb, Complex.ofReal_re]

end
end Gap
