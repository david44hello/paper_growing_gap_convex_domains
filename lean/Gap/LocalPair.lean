-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Limiting
public import Gap.FixedPatch
public import Gap.Reflection

/-!
# The boundary-volume pairing on a fixed set and its dilates (§7)

The geometric input is the unit-ball De Giorgi limit used in `Gap.FixedPatch`.
The two kernel inputs are the integrable envelope from decay and the common
half-space integral of §4. Continuity of the profiles supplies measurability
and a uniform constant bound. The boundary measure already includes the
restriction to the retained set.
-/

@[expose] public section
namespace Gap
namespace LocalPair

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

noncomputable section
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "oneE" => (fun _ : E => (1 : ℝ))

variable {U : Set (EuclideanSpace ℝ (Fin d))}
  {N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : Measure (EuclideanSpace ℝ (Fin d))} {w b : ℝ → ℝ}
local notation "L" => pairingKernel (pairingSphereMeasure E) w b

private theorem indicator_eq {S T : Set E} {x y : E} (h : x ∈ S ↔ y ∈ T) :
    S.indicator oneE x = T.indicator oneE y := by
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem (h.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt h.mpr hx)]

/-- Substitution by `-R • u` changes the inner tangent half-space in the
blow-up to the positive half-space in the pairing. The Jacobian is `R ^ d`. -/
theorem ball_error_eq (U : Set E) (x n : E) (r : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ z in ball (0 : E) R, |U.indicator oneE (x - r⁻¹ • z) -
      {z : E | 0 < ⟪n, z⟫}.indicator oneE z|) =
      R ^ d * FixedPatch.indicatorError U x n (r / R) := by
  let f := fun z : E => |U.indicator oneE (x - r⁻¹ • z) -
    {z : E | 0 < ⟪n, z⟫}.indicator oneE z|
  have hscale := Measure.setIntegral_comp_smul volume f (ball (0 : E) 1)
    (neg_ne_zero.mpr hR.ne')
  rw [smul_unitBall (neg_ne_zero.mpr hR.ne'), norm_neg, Real.norm_eq_abs,
    abs_of_pos hR, finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow,
    abs_neg, abs_of_pos hR, smul_eq_mul] at hscale
  have heq : FixedPatch.indicatorError U x n (r / R) =
      ∫ u in ball (0 : E) 1, f (-R • u) := by
    refine integral_congr_ae (.of_forall fun u => ?_)
    have hu : u ∈ FixedPatch.blowUp U x (r / R) ↔ x - r⁻¹ • (-R • u) ∈ U := by
      rw [FixedPatch.blowUp, mem_ofPred_eq, inv_div]
      simp only [div_eq_mul_inv,
        neg_smul, smul_neg, sub_neg_eq_add, smul_smul, mul_comm R, add_comm x]
    have hh : u ∈ FixedPatch.innerHalf 0 n ↔ 0 < ⟪n, -R • u⟫ := by
      simp only [FixedPatch.innerHalf, mem_ofPred_eq, sub_zero, real_inner_smul_right,
        neg_mul, neg_pos]
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hR (b := ⟪n, u⟫) (c := 0)).symm
    dsimp only [f]
    rw [indicator_eq hu, indicator_eq (T := {z : E | 0 < ⟪n, z⟫}) (y := -R • u) hh]
  rw [heq, hscale, mul_inv_cancel_left₀ (pow_ne_zero d hR.ne')]

/-- The single unit-ball limit implies local L¹ convergence in the coordinates
of the pairing on every fixed ball. -/
theorem tendsto_ball_error {x n : E}
    (hDG : Tendsto (FixedPatch.indicatorError U x n) atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) :
    Tendsto (fun r : ℝ => ∫ z in ball (0 : E) R, |U.indicator oneE (x - r⁻¹ • z) -
      {z : E | 0 < ⟪n, z⟫}.indicator oneE z|) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r / R) atTop atTop := tendsto_id.atTop_div_const hR
  rw [funext (fun r => ball_error_eq U x n r hR)]
  simpa only [Function.comp_def, mul_zero] using (hDG.comp h).const_mul (R ^ d)

/-- Joint measurability follows by integrating out first `q`, then `p`. -/
theorem measurable_kernel (hw : Continuous w) (hb : Continuous b) :
    Measurable (fun a : E × E => L a.1 a.2) := by
  have h : Continuous (fun a : ((E × E) × E) × E =>
      pairingIntegrand w b a.1.1.1 a.1.1.2 a.1.2 a.2) := by
    unfold pairingIntegrand pairingAmplitude pairingFieldAmplitude
    fun_prop
  have hq := h.stronglyMeasurable.integral_prod_right' (ν := pairingSphereMeasure E)
  exact (hq.integral_prod_right' (ν := pairingSphereMeasure E)).measurable

/-- Compactness bounds the amplitude on the three unit spheres. The sine
factor has absolute value at most one for all displacements. -/
theorem kernel_bounded (hw : Continuous w) (hb : Continuous b) :
    ∃ B : ℝ, ∀ n : E, ‖n‖ = 1 → ∀ z : E, |L n z| ≤ B := by
  let μ := pairingSphereMeasure E
  have hs : ∀ᵐ p ∂μ, p ∈ sphere (0 : E) 1 := ae_mem_pairingSphereMeasure
  have hA : Continuous (fun a : E × E × E => pairingAmplitude w b a.1 a.2.1 a.2.2) := by
    unfold pairingAmplitude pairingFieldAmplitude
    fun_prop
  have hc := isCompact_sphere (0 : E) 1
  obtain ⟨C, hC⟩ := (hc.prod (hc.prod hc)).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨∫ _p, ∫ _q, C ∂μ ∂μ, fun n hn z => ?_⟩
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_const _) ?_
  filter_upwards [hs] with p hp
  refine norm_integral_le_of_norm_le (integrable_const _) ?_
  filter_upwards [hs] with q hq
  rw [pairingIntegrand, norm_mul, Real.norm_eq_abs (Real.sin _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)).trans
    (hC (n, p, q) ⟨by simpa [mem_sphere] using hn, hp, hq⟩)

private theorem indicator_range (S : Set E) (x : E) :
    S.indicator oneE x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private theorem mul_bound {a l G : ℝ} (hl : |l| ≤ G) (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖l * a‖ ≤ G := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha.2).trans hl

variable {g : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}

/-- Absolute integrability with respect to the product measure for any
displacement scale `s`. In particular the iterated integral is well defined. -/
theorem integrable_pairing [IsFiniteMeasure σ] (hU : MeasurableSet U) (hN : Measurable N)
    (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1) (hw : Continuous w) (hb : Continuous b)
    (hg : Integrable g volume) (hL : ∀ n : E, ‖n‖ = 1 → ∀ z : E, |L n z| ≤ g z)
    (s : ℝ) :
    Integrable (fun a : E × E => L (N a.1) a.2 * U.indicator oneE (a.1 - s • a.2))
      (σ.prod (volume : Measure E)) := by
  have hm := (measurable_kernel (d := d) hw hb).comp
    (show Measurable (fun a : E × E => (N a.1, a.2)) by fun_prop)
  have hi := ((show Measurable oneE from measurable_const).indicator hU).comp
    (show Measurable (fun a : E × E => a.1 - s • a.2) by fun_prop)
  have hmeas := (hm.mul hi).aestronglyMeasurable (μ := σ.prod (volume : Measure E))
  simp only [Function.comp_def] at hmeas
  refine (hg.comp_snd σ).mono' hmeas ?_
  have hu : ∀ᵐ a ∂σ.prod (volume : Measure E), ‖N a.1‖ = 1 :=
    Measure.quasiMeasurePreserving_fst.ae hunit
  filter_upwards [hu] with a ha
  exact mul_bound (hL (N a.1) ha a.2) (indicator_range _ _)

/-- Pointwise pairing limit at a point with a unit normal and a De Giorgi
blow-up. The equality for this particular half-space is the only input
used to identify the limiting integral. -/
theorem tendsto_inner {x n : E} (hU : MeasurableSet U) (hn : ‖n‖ = 1)
    (hw : Continuous w) (hb : Continuous b) (hg : Integrable g volume)
    (hL : ∀ z : E, |L n z| ≤ g z)
    (hDG : Tendsto (FixedPatch.indicatorError U x n) atTop (𝓝 0))
    (hhalf : (∫ z in {z : E | 0 < ⟪n, z⟫}, L n z) = c) :
    Tendsto (fun r : ℝ => ∫ z, L n z * U.indicator oneE (x - r⁻¹ • z))
      atTop (𝓝 c) := by
  let H := {z : E | 0 < ⟪n, z⟫}
  let a := fun (r : ℝ) (z : E) => U.indicator oneE (x - r⁻¹ • z)
  have hH : MeasurableSet H := by
    unfold H
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hm : Measurable (L n) := by
    simpa only [Function.comp_def] using (measurable_kernel (d := d) hw hb).comp
      (show Measurable (fun z : E => (n, z)) by fun_prop)
  have ha (r : ℝ) : Measurable (a r) := by
    simpa only [a, Function.comp_def] using
      ((show Measurable oneE from measurable_const).indicator hU).comp
        (show Measurable (fun z : E => x - r⁻¹ • z) by fun_prop)
  have ha₀ : Measurable (H.indicator oneE) := measurable_const.indicator hH
  have he : (∫ z, L n z * H.indicator oneE z) = c := by
    rw [← hhalf, ← integral_indicator hH]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [← indicator_mul_right]
    simp
  obtain ⟨B, hB⟩ := kernel_bounded (d := d) hw hb
  rw [← he]
  refine tendsto_kernel_pairing_of_local_L1 («L» := L n) (a := a) (a₀ := H.indicator oneE)
    hg hL (hB n hn) (fun _ _ => indicator_range _ _) (indicator_range H)
    (fun r => hg.mono' (hm.mul (ha r)).aestronglyMeasurable
      (.of_forall fun z => mul_bound (hL z) (indicator_range _ _)))
    (hg.mono' (hm.mul ha₀).aestronglyMeasurable
      (.of_forall fun z => mul_bound (hL z) (indicator_range _ _)))
    ?_ (tendsto_ball_error hDG)
  intro r R _
  have h1 : Integrable oneE (volume.restrict (ball (0 : E) R)) :=
    integrableOn_const measure_ball_lt_top.ne
  have hu : Integrable (a r) (volume.restrict (ball (0 : E) R)) :=
    h1.indicator ((show Measurable (fun z : E => x - r⁻¹ • z) by fun_prop) hU)
  exact (hu.sub (h1.indicator hH)).abs

/-- The §7 limit on the original boundary. Here `σ` is already restricted
to the chosen piece. Only measurability of the open set is used, and the
normal need only be unit almost everywhere for this measure. -/
theorem tendsto_pairing [IsFiniteMeasure σ] (hU : MeasurableSet U) (hN : Measurable N)
    (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1) (hw : Continuous w) (hb : Continuous b)
    (hg : Integrable g volume) (hL : ∀ n : E, ‖n‖ = 1 → ∀ z : E, |L n z| ≤ g z)
    (hDG : ∀ᵐ x ∂σ, Tendsto (FixedPatch.indicatorError U x (N x)) atTop (𝓝 0))
    (hhalf : ∀ n : E, ‖n‖ = 1 → (∫ z in {z : E | 0 < ⟪n, z⟫}, L n z) = c) :
    Tendsto (fun r : ℝ => ∫ x, (∫ z, L (N x) z * U.indicator oneE (x - r⁻¹ • z)) ∂σ)
      atTop (𝓝 (c * σ.real univ)) := by
  have hc : (∫ _x : E, c ∂σ) = c * σ.real univ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [← hc]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : E => ∫ z, g z)
    (.of_forall fun r => ?_) (.of_forall fun r => ?_) (integrable_const _) ?_
  · exact (integrable_pairing hU hN hunit hw hb hg hL r⁻¹).integral_prod_left.aestronglyMeasurable
  · filter_upwards [hunit] with x hx
    exact norm_integral_le_of_norm_le hg
      (.of_forall fun z => mul_bound (hL _ hx z) (indicator_range _ _))
  · filter_upwards [hunit, hDG] with x hx hdg
    exact tendsto_inner hU hx hw hb hg (hL _ hx) hdg (hhalf _ hx)

/-- For Hausdorff area on the retained set, the scaled image measure in
`pairing_dilate` is exactly Hausdorff area restricted to its dilate. -/
theorem hausdorff_restrict_dilate (S : Set E) {r : ℝ} (hr : 0 < r) :
    (μH[(d - 1 : ℕ)]).restrict (r • S) =
      ENNReal.ofReal (r ^ (d - 1)) • ((μH[(d - 1 : ℕ)]).restrict S).map (fun x => r • x) := by
  have hc : ((‖r‖₊ ^ (d - 1) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r ^ (d - 1)) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hr]
  ext A hA
  have hA' : A ∩ r • S = r • ((fun x => r • x) ⁻¹' A ∩ S) := by
    ext y
    rw [mem_inter_iff, mem_smul_set_iff_inv_smul_mem₀ hr.ne',
      mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_inter_iff, mem_preimage, smul_inv_smul₀ hr.ne']
  rw [Measure.restrict_apply hA, smul_apply, Measure.map_apply (measurable_const_smul r) hA,
    Measure.restrict_apply ((measurable_const_smul r) hA), hA',
    Measure.hausdorffMeasure_smul₀ (by positivity) hr.ne', NNReal.rpow_natCast, ← hc]
  rfl

/-- Rescale the actual pairing at every positive radius. The surface factor is
part of the specified measure. The map is a measurable equivalence, so this
identity itself requires no integrability hypothesis. -/
theorem pairing_dilate (U : Set E) (N : E → E) (σ : Measure E)
    (w b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y, (∫ z, pairingKernel (pairingSphereMeasure E) w b (N (r⁻¹ • y)) z *
        (r • U).indicator oneE (y - z))
      ∂(ENNReal.ofReal (r ^ (d - 1)) • σ.map (fun x => r • x))) =
      r ^ (d - 1) * ∫ x, (∫ z, pairingKernel (pairingSphereMeasure E) w b (N x) z *
        U.indicator oneE (x - r⁻¹ • z)) ∂σ := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  let F := fun y : E => ∫ z, pairingKernel (pairingSphereMeasure E) w b (N (r⁻¹ • y)) z *
    (r • U).indicator oneE (y - z)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le _), smul_eq_mul]
  congr 1
  change (∫ y, F y ∂σ.map e) = _
  rw [integral_map_equiv]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change F (r • x) = _
  dsimp only [F]
  rw [inv_smul_smul₀ hr.ne']
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hu : r • x - z ∈ r • U ↔ x - r⁻¹ • z ∈ U := by
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', smul_sub, inv_smul_smul₀ hr.ne']
  exact congrArg (fun a => pairingKernel (pairingSphereMeasure E) w b (N x) z * a)
    (indicator_eq hu)

/-- The product integrand for the actual pairing on `r • U` is integrable
for the scaled image measure and transported normal. -/
theorem integrable_pairing_dilate [IsFiniteMeasure σ] (hU : MeasurableSet U) (hN : Measurable N)
    (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1) (hw : Continuous w) (hb : Continuous b)
    (hg : Integrable g volume) (hL : ∀ n : E, ‖n‖ = 1 → ∀ z : E, |L n z| ≤ g z)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun a : E × E => L (N (r⁻¹ • a.1)) a.2 * (r • U).indicator oneE (a.1 - a.2))
      ((ENNReal.ofReal (r ^ (d - 1)) • σ.map (fun x => r • x)).prod (volume : Measure E)) := by
  let τ := ENNReal.ofReal (r ^ (d - 1)) • σ.map (fun x => r • x)
  let Nr := fun y : E => N (r⁻¹ • y)
  have : IsFiniteMeasure τ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hNr : Measurable Nr := hN.comp (measurable_const_smul _)
  have hu : ∀ᵐ y ∂τ, ‖Nr y‖ = 1 := by
    apply Measure.ae_smul_measure
    apply (ae_map_iff (measurable_const_smul r).aemeasurable
      (measurableSet_eq_fun hNr.norm measurable_const)).mpr
    simpa only [Nr, inv_smul_smul₀ hr.ne'] using hunit
  simpa only [one_smul] using
    integrable_pairing (hU.const_smul₀ r) hNr hu hw hb hg hL 1

/-- The normalized pairing on the dilated set tends to the half-space
constant times the retained area, as in §7. -/
theorem tendsto_pairing_dilate [IsFiniteMeasure σ] (hU : MeasurableSet U) (hN : Measurable N)
    (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1) (hw : Continuous w) (hb : Continuous b)
    (hg : Integrable g volume) (hL : ∀ n : E, ‖n‖ = 1 → ∀ z : E, |L n z| ≤ g z)
    (hDG : ∀ᵐ x ∂σ, Tendsto (FixedPatch.indicatorError U x (N x)) atTop (𝓝 0))
    (hhalf : ∀ n : E, ‖n‖ = 1 → (∫ z in {z : E | 0 < ⟪n, z⟫}, L n z) = c) :
    Tendsto (fun r : ℝ =>
      (∫ y, (∫ z, L (N (r⁻¹ • y)) z * (r • U).indicator oneE (y - z))
        ∂(ENNReal.ofReal (r ^ (d - 1)) • σ.map (fun x => r • x))) / r ^ (d - 1))
      atTop (𝓝 (c * σ.real univ)) := by
  apply (tendsto_pairing hU hN hunit hw hb hg hL hDG hhalf).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [pairing_dilate U N σ w b hr, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]

end
end LocalPair
end Gap
