-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Coordinate

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section
namespace Gap

variable {d : ℕ} {T : Space d → Space d}

/-- The half-space indicator is constant on each line parallel to its boundary,
including the lines in the boundary. Thus line integration by parts applies to
the indicator itself without smoothing it. -/
private theorem green_tangent (n v : Space d) (hv : ⟪n,v⟫ = 0)
    (hT : Differentiable ℝ T)
    (h₀ : IntegrableOn T {z | 0 < ⟪n,z⟫})
    (h₁ : IntegrableOn (fderiv ℝ T) {z | 0 < ⟪n,z⟫}) :
    ∫ z in {z | 0 < ⟪n,z⟫}, fderiv ℝ T z v = 0 := by
  let H := {z | 0 < ⟪n,z⟫}
  have hm : MeasurableSet H := measurableSet_lt measurable_const (measurable_const.inner measurable_id)
  let χ := H.indicator (fun _ => (1 : ℝ))
  have hχ (z : Space d) : HasLineDerivAt ℝ χ 0 z v := by
    have hc : (fun t : ℝ => χ (z + t • v)) = (fun _ : ℝ => χ z) := by
      funext t
      simp [χ, Set.indicator, H, inner_add_right, real_inner_smul_right, hv]
    rw [HasLineDerivAt, hc]
    exact hasDerivAt_const _ _
  let B : ℝ →L[ℝ] Space d →L[ℝ] Space d := ContinuousLinearMap.lsmul ℝ ℝ
  have hmul (f : Space d → Space d) : (fun z => B (χ z) (f z)) = H.indicator f := by
    funext z
    change χ z • f z = _
    by_cases hz : z ∈ H <;> simp [χ, hz]
  let D := fun z => fderiv ℝ T z v
  have hi : IntegrableOn D H := (ContinuousLinearMap.apply ℝ (Space d) v).integrable_comp h₁
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := χ) (f' := fun _ => 0) (g := T) (g' := D) (v := v) (B := B)
    (by simp) (by rw [hmul, integrable_indicator_iff hm]; exact hi)
    (by rw [hmul, integrable_indicator_iff hm]; exact h₀)
    (fun z _ => hχ z) (fun z _ => (hT z).hasFDerivAt.hasLineDerivAt v)
  rw [hmul, integral_indicator hm] at h
  simpa using h

/-- A frame sends the product of the transverse space and positive heights
onto the open positive half-space with restricted Lebesgue measure. -/
private theorem green_preserving (e : SphereFrame d) :
    MeasurePreserving e.point (volume.prod (volume.restrict (Ioi 0)))
      (volume.restrict {z | 0 < ⟪e.axis,z⟫}) := by
  have hm : MeasurableSet {z | 0 < ⟪e.axis,z⟫} :=
    measurableSet_lt measurable_const (measurable_const.inner measurable_id)
  have hpre : e.point ⁻¹' {z | 0 < ⟪e.axis,z⟫} = univ ×ˢ Ioi 0 := by
    ext p
    simp
    rw [real_inner_comm, e.inner_axis]
  have hp := e.point_preserving.restrict_preimage hm
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hp
  exact hp

private theorem green_line (e : SphereFrame d) (y : Space (d - 1)) (t : ℝ) :
    e.point (y,t) = e.point (y,0) + t • e.axis := by
  rw [SphereFrame.axis, SphereFrame.point, SphereFrame.point, SphereFrame.point, ← map_smul,
    ← map_add]
  change _ = e (WithLp.toLp 2 (y + t • (0 : Space (d - 1)), (0 : ℝ) + t • (1 : ℝ)))
  simp

/-- Integrability of both the field and its normal derivative gives a zero
limit at positive infinity on almost every normal ray. The same calculation
proves integrability of the boundary values. -/
private theorem green_normal (e : SphereFrame d) (hT : Differentiable ℝ T)
    (h₀ : IntegrableOn T {z | 0 < ⟪e.axis,z⟫})
    (h₁ : IntegrableOn (fderiv ℝ T) {z | 0 < ⟪e.axis,z⟫}) :
    Integrable (fun y => T (e.point (y,0))) ∧
    (∫ z in {z | 0 < ⟪e.axis,z⟫}, fderiv ℝ T z e.axis) =
      -(∫ y, T (e.point (y,0))) := by
  let D := fun z => fderiv ℝ T z e.axis
  have hD : Integrable D (volume.restrict {z | 0 < ⟪e.axis,z⟫}) :=
    (ContinuousLinearMap.apply ℝ (Space d) e.axis).integrable_comp h₁
  have hp := green_preserving e
  have hDp := hp.integrable_comp_of_integrable hD
  have hTp := hp.integrable_comp_of_integrable (g := T) h₀
  have heq : (fun y => ∫ t in Ioi 0, D (e.point (y,t))) =ᵐ[volume]
      (fun y => -T (e.point (y,0))) := by
    filter_upwards [hDp.prod_right_ae, hTp.prod_right_ae] with y hd ht
    have hdline (t : ℝ) : HasDerivAt (fun s => e.point (y,s)) e.axis t := by
      rw [funext (green_line e y)]
      simpa using (((hasDerivAt_id' t).smul_const e.axis).const_add (e.point (y,0)))
    have hder (t : ℝ) :
        HasDerivAt (fun s => T (e.point (y,s))) (D (e.point (y,t))) t :=
      (hT _).hasFDerivAt.comp_hasDerivAt t (hdline t)
    have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (a := 0) (fun t _ => hder t) hd ht
    exact (integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hder t) hd hlim).trans
      (zero_sub _)
  constructor
  · simpa using (hDp.integral_prod_left.congr heq).neg
  · change (∫ z in {z | 0 < ⟪e.axis,z⟫}, D z) = _
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hD.aestronglyMeasurable)]
    exact (integral_prod _ hDp).trans ((integral_congr_ae heq).trans (integral_neg _))

/-- A map vanishing on the tangent hyperplane factors through its normal
coordinate. Its trace is therefore its normal entry. -/
private theorem green_trace (e : SphereFrame d) (J : Space d →L[ℝ] Space d)
    (hJ : ∀ v, ⟪e.axis,v⟫ = 0 → J v = 0) :
    LinearMap.trace ℝ (Space d) J.toLinearMap = ⟪e.axis,J e.axis⟫ := by
  have hr : J.toLinearMap = (innerSL ℝ e.axis).toLinearMap.smulRight (J e.axis) := by
    apply LinearMap.ext
    intro v
    change J v = ⟪e.axis,v⟫ • J e.axis
    have hv : ⟪e.axis, v - ⟪e.axis,v⟫ • e.axis⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_axis]
      ring
    simpa only [map_sub, map_smul, sub_eq_zero] using hJ _ hv
  rw [hr, LinearMap.trace_smulRight]
  rfl

private def greenTrace (d : ℕ) : (Space d →L[ℝ] Space d) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ (Space d)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

/-- Half-space divergence theorem in the frame of the paper. The field is
differentiable and both it and its full derivative are integrable on the
open half-space. The outward unit normal is `-e.axis`, accounting for the
minus sign on the divergence. -/
theorem halfSpace_divergence_of_integrable (e : SphereFrame d) (hT : Differentiable ℝ T)
    (h₀ : IntegrableOn T {z | 0 < ⟪e.axis,z⟫})
    (h₁ : IntegrableOn (fderiv ℝ T) {z | 0 < ⟪e.axis,z⟫}) :
    (∫ z in {z | 0 < ⟪e.axis,z⟫}, -(LinearMap.trace ℝ (Space d) (fderiv ℝ T z).toLinearMap)) =
      ∫ y : Space (d - 1), ⟪T (e.point (y,0)),e.axis⟫ := by
  let H := {z | 0 < ⟪e.axis,z⟫}
  let J := ∫ z in H, fderiv ℝ T z
  have hJ (v : Space d) : J v = ∫ z in H, fderiv ℝ T z v :=
    ContinuousLinearMap.integral_apply h₁ v
  have hker (v : Space d) (hv : ⟪e.axis,v⟫ = 0) : J v = 0 :=
    (hJ v).trans (green_tangent e.axis v hv hT h₀ h₁)
  obtain ⟨hi, hn⟩ := green_normal e hT h₀ h₁
  let : CompleteSpace (Space d →L[ℝ] Space d) := FiniteDimensional.completeSpace ℝ _
  change (∫ z in H, -(greenTrace d (fderiv ℝ T z))) = _
  rw [integral_neg, (greenTrace d).integral_comp_comm h₁]
  change -(LinearMap.trace ℝ (Space d) J.toLinearMap) = _
  rw [green_trace e J hker, hJ, hn, inner_neg_right, neg_neg, ← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

private theorem green_integrable {F : Type*} [NormedAddCommGroup F] {f : Space d → F}
    {C : ℝ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ z, ‖f z‖ ≤ C / (1 + ‖z‖)^(d+3)) : Integrable f := by
  have hm : (Module.finrank ℝ (Space d) : ℝ) < ((d + 3 : ℕ) : ℝ) := by
    simp only [Space, finrank_euclideanSpace_fin]
    exact_mod_cast (show d < d + 3 by omega)
  have hi := (integrable_one_add_norm (μ := (volume : Measure (Space d))) hm).const_mul C
  refine hi.mono' hf (ae_of_all _ fun z => ?_)
  change ‖f z‖ ≤ C * (1 + ‖z‖) ^ (-((d+3 : ℕ) : ℝ))
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖), Real.rpow_natCast, ← div_eq_mul_inv]
  exact h z

/-- Absolute integrability of both scalar integrands in the half-space identity,
including the restriction of the field to the boundary. -/
theorem halfSpace_divergence_integrable (e : SphereFrame d) {C₀ C₁ : ℝ}
    (hT : Differentiable ℝ T)
    (h₀ : ∀ z, ‖T z‖ ≤ C₀ / (1 + ‖z‖)^(d+3))
    (h₁ : ∀ z, ‖fderiv ℝ T z‖ ≤ C₁ / (1 + ‖z‖)^(d+3)) :
    IntegrableOn (fun z => -(LinearMap.trace ℝ (Space d) (fderiv ℝ T z).toLinearMap))
      {z | 0 < ⟪e.axis,z⟫} ∧
    Integrable (fun y : Space (d - 1) => ⟪T (e.point (y,0)),e.axis⟫) := by
  have hi := green_integrable hT.continuous.aestronglyMeasurable h₀
  have hd := green_integrable (measurable_fderiv ℝ T).aestronglyMeasurable h₁
  exact ⟨((greenTrace d).integrable_comp hd).neg.integrableOn,
    (green_normal e hT hi.integrableOn hd.integrableOn).1.inner_const e.axis⟩

/-- The half-space identity for the decay rate used in the boundary pairing.
The field and operator-norm derivative estimates may have different constants.
No continuity of the derivative or separate trace estimate is needed. -/
theorem halfSpace_divergence (e : SphereFrame d) {C₀ C₁ : ℝ} (hT : Differentiable ℝ T)
    (h₀ : ∀ z, ‖T z‖ ≤ C₀ / (1 + ‖z‖)^(d+3))
    (h₁ : ∀ z, ‖fderiv ℝ T z‖ ≤ C₁ / (1 + ‖z‖)^(d+3)) :
    (∫ z in {z | 0 < ⟪e.axis,z⟫}, -(LinearMap.trace ℝ (Space d) (fderiv ℝ T z).toLinearMap)) =
      ∫ y : Space (d - 1), ⟪T (e.point (y,0)),e.axis⟫ :=
  halfSpace_divergence_of_integrable e hT
    (green_integrable hT.continuous.aestronglyMeasurable h₀).integrableOn
    (green_integrable (measurable_fderiv ℝ T).aestronglyMeasurable h₁).integrableOn

end Gap
end
