-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Chart
public import Gap.Rotation

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section
namespace Gap

/-! # Coordinates for the slab estimate

`chart_input_of_hemisphere` isolates the upper graph area identity in a fixed
orthogonal splitting. The final section proves that identity from cone volume,
so `chart_input` requires only the dimension bound. -/

variable {d : ℕ}

/-- An orthogonal splitting with the final factor reserved for the normal. -/
abbrev SphereFrame (d : ℕ) := WithLp 2 (Cylinder (d - 1)) ≃ₗᵢ[ℝ] Space d

/-- One reference splitting, chosen independently of the slab and the caps. -/
def coordinateFrame (hd : 2 ≤ d) : SphereFrame d := by
  have hdim : Module.finrank ℝ (WithLp 2 (Cylinder (d - 1))) = d := by
    rw [(WithLp.linearEquiv 2 ℝ (Cylinder (d - 1))).finrank_eq]
    simp [Cylinder, Space, Module.finrank_prod]
    omega
  exact ((stdOrthonormalBasis ℝ _).reindex (finCongr hdim)).repr

namespace SphereFrame

variable (e : SphereFrame d)

/-- Coordinates on the ordinary product carrying product Lebesgue measure. -/
def point (z : Cylinder (d - 1)) : Space d := e (WithLp.toLp 2 z)

def axis : Space d := e.point (0, 1)

theorem point_preserving : MeasurePreserving e.point :=
  e.measurePreserving.comp (WithLp.volume_preserving_toLp (Space (d - 1)) ℝ)

theorem inner_point (x z : Cylinder (d - 1)) :
    ⟪e.point x, e.point z⟫ = ⟪z.1, x.1⟫ + z.2 * x.2 := by
  rw [point, point, e.inner_map_map, WithLp.prod_inner_apply]
  simp [real_inner_comm z.1 x.1, RCLike.inner_apply]

theorem inner_axis (x : Cylinder (d - 1)) : ⟪e.point x, e.axis⟫ = x.2 := by
  simp [axis, inner_point]

theorem norm_axis : ‖e.axis‖ = 1 := by
  have h : ⟪e.axis, e.axis⟫ = 1 := e.inner_axis (0, 1)
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg e.axis]

/-- The physical height runs downwards from the plane at height c. -/
def physical (c : ℝ) (z : Cylinder (d - 1)) : Space d :=
  c • e.axis - e.point z

theorem physical_preserving (c : ℝ) : MeasurePreserving (e.physical c) :=
  (Measure.measurePreserving_sub_left volume (c • e.axis)).comp e.point_preserving

theorem physical_height (c : ℝ) (z : Cylinder (d - 1)) :
    ⟪e.axis, e.physical c z⟫ = c - z.2 := by
  rw [physical, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_axis, real_inner_comm, inner_axis]
  ring

/-- Positive graph height on the transverse open unit ball. -/
def upper {m : ℕ} (y : Space m) : ℝ := Real.sqrt (1 - ‖y‖^2)

def graph (h : Space (d - 1) → ℝ) (y : Space (d - 1)) : Space d :=
  e.point (y, h y)

theorem measurable_graph {h : Space (d - 1) → ℝ} (hh : Measurable h) :
    Measurable (e.graph h) :=
  e.point_preserving.measurable.comp (measurable_id.prodMk hh)

/-- The area identity for the open upper hemisphere in this one frame.
The measure on the right is dy / |h(y)| on the open ball, pushed forward
by the graph. There is no claim about the equator. -/
def HemisphereArea : Prop :=
  (surface d).restrict {p | 0 < ⟪p, e.axis⟫} =
    (capMeasure {y : Space (d - 1) | ‖y‖ < 1} (fun y => 1 / |upper y|)).map
      (e.graph upper)

theorem measurable_upper {m : ℕ} : Measurable (upper (m := m)) :=
  (measurable_const.sub (measurable_norm.pow_const 2)).sqrt

private theorem measurable_positive (u : Space d) : MeasurableSet {p | 0 < ⟪p, u⟫} :=
  measurableSet_lt measurable_const (measurable_id.inner measurable_const)

/-- Orthogonal invariance of the cone definition transfers the area identity
from a single reference frame to every other orthogonal splitting. -/
theorem HemisphereArea.transport {e : SphereFrame d} (ha : e.HemisphereArea)
    (f : SphereFrame d) : f.HemisphereArea := by
  let R := e.symm.trans f
  have hpoint (z) : R (e.point z) = f.point z := by simp [R, point]
  have haxis : R e.axis = f.axis := hpoint _
  have hpre : R ⁻¹' {p | 0 < ⟪p, f.axis⟫} = {p | 0 < ⟪p, e.axis⟫} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, ← haxis, R.inner_map_map]
  have hR := ((surface_measurePreserving R).restrict_preimage
    (measurable_positive f.axis)).map_eq
  unfold HemisphereArea at ha ⊢
  rw [hpre, ha, Measure.map_map R.continuous.measurable
    (e.measurable_graph measurable_upper)] at hR
  have hgraph : R ∘ e.graph upper = f.graph upper := funext fun y => hpoint (y, upper y)
  rw [hgraph] at hR
  exact hR.symm

/-- Reflection of the final coordinate only, keeping y unchanged. -/
def flip : SphereFrame d :=
  (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
    (LinearIsometryEquiv.neg ℝ)).trans e

theorem flip_axis : e.flip.axis = -e.axis := by
  change e (WithLp.toLp 2 ((0 : Space (d - 1)), -(1 : ℝ))) =
    -e (WithLp.toLp 2 ((0 : Space (d - 1)), (1 : ℝ)))
  rw [← map_neg]
  change _ = e (WithLp.toLp 2 (-(0 : Space (d - 1)), -(1 : ℝ)))
  rw [neg_zero]

/-- The southern identity follows by reflecting the upper graph in its base. -/
theorem HemisphereArea.lower {e : SphereFrame d} (ha : e.HemisphereArea) :
    (surface d).restrict {p | ⟪p, e.axis⟫ < 0} =
      (capMeasure {y : Space (d - 1) | ‖y‖ < 1} (fun y => 1 / |-upper y|)).map
        (e.graph (fun y => -upper y)) := by
  have h := ha.transport e.flip
  unfold HemisphereArea at h
  have hg : e.flip.graph upper = e.graph (fun y => -upper y) := rfl
  simpa only [flip_axis, inner_neg_right, neg_pos, hg, abs_neg] using h

theorem upper_sphere {m : ℕ} (y : Space m) (hy : ‖y‖ < 1) :
    ‖y‖^2 + upper y ^ 2 = 1 := by
  rw [upper, Real.sq_sqrt (by nlinarith [norm_nonneg y] : 0 ≤ 1 - ‖y‖^2)]
  ring

theorem lower_sphere {m : ℕ} (y : Space m) (hy : ‖y‖ < 1) :
    ‖y‖^2 + (-upper y) ^ 2 = 1 := by
  rw [neg_sq, upper_sphere y hy]

/-- Restrict either graph to the strict cap. The translation c in physical
space contributes the phase offset −c h(y), independent of z. -/
def capGraph (c τ : ℝ) (h : Space (d - 1) → ℝ) (hh : Measurable h)
    (hs : ∀ y, ‖y‖ < 1 → ‖y‖^2 + h y ^ 2 = 1) : Hemisphere (e.physical c) τ where
  D := {y | τ / 4 < |h y|} ∩ {y | ‖y‖ < 1}
  h := h
  dir := e.graph h
  offset := fun y => -(c * h y)
  domain := (measurableSet_lt measurable_const hh.abs).inter
    (measurableSet_lt measurable_norm measurable_const)
  height := hh
  direction := e.measurable_graph hh
  measurable := (measurable_const.mul hh).neg
  sphere := fun y hy => hs y hy.2
  margin := fun _ hy => le_of_lt hy.1
  coords := by
    intro y _ z
    rw [physical, neg_sub, inner_sub_right, real_inner_smul_right, graph, inner_axis,
      inner_point, sub_eq_add_neg]

private theorem measurable_caps (u : Space d) (τ : ℝ) :
    MeasurableSet {p | τ / 4 < |⟪p, u⟫|} :=
  measurableSet_lt measurable_const (measurable_id.inner measurable_const).abs

/-- Restriction commutes first with pushforward and then with the density.
The height cut in parameter space is exactly the preimage of the cap. -/
theorem capGraph_measure (c τ : ℝ) (h : Space (d - 1) → ℝ) (hh : Measurable h)
    (hs : ∀ y, ‖y‖ < 1 → ‖y‖^2 + h y ^ 2 = 1) {s : Set (Space d)}
    (ha : (surface d).restrict s =
      (capMeasure {y : Space (d - 1) | ‖y‖ < 1} (fun y => 1 / |h y|)).map (e.graph h)) :
    (surface d).restrict ({p | τ / 4 < |⟪p, e.axis⟫|} ∩ s) =
      (e.capGraph c τ h hh hs).σ := by
  have hm : MeasurableSet {y | τ / 4 < |h y|} := measurableSet_lt measurable_const hh.abs
  have hp : e.graph h ⁻¹' {p | τ / 4 < |⟪p, e.axis⟫|} = {y | τ / 4 < |h y|} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, graph, inner_axis]
  rw [← Measure.restrict_restrict (measurable_caps e.axis τ), ha,
    Measure.restrict_map (e.measurable_graph hh) (measurable_caps e.axis τ), hp,
    capMeasure, restrict_withDensity hm, Measure.restrict_restrict hm]
  rfl

/-- Strictly positive τ excludes the equator. The two pieces are disjoint
as sets, so no boundary-null assumption enters the decomposition. -/
theorem caps_split (τ : ℝ) (ht : 0 < τ) :
    caps e.axis τ =
      (surface d).restrict ({p | τ / 4 < |⟪p, e.axis⟫|} ∩ {p | 0 < ⟪p, e.axis⟫}) +
      (surface d).restrict ({p | τ / 4 < |⟪p, e.axis⟫|} ∩ {p | ⟪p, e.axis⟫ < 0}) := by
  let S := {p | τ / 4 < |⟪p, e.axis⟫|}
  let N := {p | 0 < ⟪p, e.axis⟫}
  let L := {p | ⟪p, e.axis⟫ < 0}
  have hm : MeasurableSet L := measurableSet_lt (measurable_id.inner measurable_const)
    measurable_const
  have hdis : Disjoint (S ∩ N) (S ∩ L) := by
    refine disjoint_left.mpr fun p hn hl => ?_
    exact (show 0 < ⟪p, e.axis⟫ from hn.2).not_gt hl.2
  have hu : S = (S ∩ N) ∪ (S ∩ L) := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_left inter_subset_left)
    have hne : ⟪p, e.axis⟫ ≠ 0 := abs_pos.mp (lt_trans (by positivity : 0 < τ / 4) hp)
    exact (lt_or_gt_of_ne hne).elim (fun h => Or.inr ⟨hp, h⟩) (fun h => Or.inl ⟨hp, h⟩)
  exact (congrArg (surface d).restrict hu).trans
    (Measure.restrict_union hdis ((measurable_caps e.axis τ).inter hm))

/-- Use the inverse image of the actual domain. The unit padding accommodates
both closed faces of the given slab. The construction needs only measurability
of U, and no upper bound on τ. -/
def charts (ha : e.HemisphereArea) {U : Set (Space d)} {a H τ : ℝ}
    (hU : MeasurableSet U) (ht : 0 < τ)
    (hslab : ∀ x ∈ U, a ≤ ⟪e.axis, x⟫ ∧ ⟪e.axis, x⟫ ≤ a + H) :
    Charts U e.axis τ H where
  ρ := e.physical (a + H + 1)
  meas := (e.physical_preserving _).measurable
  V := e.physical (a + H + 1) ⁻¹' U
  slab := by
    intro z hz
    have hx := hslab (e.physical (a + H + 1) z) hz
    rw [physical_height] at hx
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  position := ((e.physical_preserving _).restrict_preimage hU).map_eq
  north := e.capGraph _ τ upper measurable_upper upper_sphere
  south := e.capGraph _ τ (fun y => -upper y) measurable_upper.neg lower_sphere
  freq := by
    rw [e.caps_split τ ht]
    exact congrArg₂ (· + ·)
      (e.capGraph_measure _ τ upper measurable_upper upper_sphere ha)
      (e.capGraph_measure _ τ (fun y => -upper y) measurable_upper.neg lower_sphere ha.lower)

end SphereFrame

/-- The area identity in any one fixed frame supplies charts simultaneously
for every slab. Reflection aligns its final axis with the prescribed unit v. -/
theorem chart_input_of_hemisphere_at {e : SphereFrame d} (h : e.HemisphereArea) :
    ChartInput d := by
  intro U v a H τ hU hv _ ht _ hslab
  obtain ⟨R, hR⟩ : ∃ R : Space d ≃ₗᵢ[ℝ] Space d, R e.axis = v :=
    ⟨_, Submodule.reflection_sub (e.norm_axis.trans hv.symm)⟩
  let f : SphereFrame d := e.trans R
  have hf : f.axis = v := hR
  rw [← hf] at hslab ⊢
  exact ⟨f.charts (h.transport f) hU.isOpen.measurableSet ht hslab⟩

/-- The single input is the textbook upper-hemisphere area formula for
the reference splitting in dimension d. -/
theorem chart_input_of_hemisphere (hd : 2 ≤ d)
    (h : (coordinateFrame hd).HemisphereArea) : ChartInput d :=
  chart_input_of_hemisphere_at h

/-! ## Upper hemisphere area from the volume of a cone

On the open ball times (0,1), the radial parametrization is injective.
Factoring its derivative into a diagonal scaling and two shears computes
the Jacobian without using an area formula for submanifolds. -/

namespace SphereFrame

open scoped ENNReal Pointwise

variable {m : ℕ}

private theorem upper_pos {y : Space m} (hy : ‖y‖ < 1) : 0 < upper y := by
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])

private def radial (z : Cylinder m) : Cylinder m := z.2 • (z.1, upper z.1)

/-- At (y,r), put h = upper y. First scale (u,t) by (r,1/h), then apply
the shears (u,t) ↦ (u + (h t) y,t) and (u,t) ↦ (u,t − ⟪y,u⟫/h).
Each shear has determinant one. -/
private def radialLin (z : Cylinder m) : Cylinder m →ₗ[ℝ] Cylinder m :=
  let h := upper z.1
  let scale := (z.2 • (LinearMap.id : Space m →ₗ[ℝ] Space m)).prodMap
    (h⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  let A := LinearMap.transvection (LinearMap.snd ℝ (Space m) ℝ) (h • z.1, (0 : ℝ))
  let B := LinearMap.transvection
    ((innerSL ℝ z.1).toLinearMap.comp (LinearMap.fst ℝ (Space m) ℝ))
    ((0 : Space m), -h⁻¹)
  B.comp (A.comp scale)

private theorem radialLin_det (z : Cylinder m) :
    (radialLin z).det = z.2 ^ m * (upper z.1)⁻¹ := by
  simp [radialLin, LinearMap.det_prodMap, Space]

private theorem radialLin_apply {z : Cylinder m} (hz : ‖z.1‖ < 1) (w : Cylinder m) :
    radialLin z w = (z.2 • w.1 + w.2 • z.1,
      w.2 * upper z.1 - z.2 * ⟪z.1, w.1⟫ / upper z.1) := by
  have hh := (upper_pos hz).ne'
  have hmul : ((upper z.1)⁻¹ * w.2) • (upper z.1 • z.1) = w.2 • z.1 := by
    rw [smul_smul, mul_comm _ (upper z.1), ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
  apply Prod.ext
  · simp [radialLin, LinearMap.transvection.apply, hmul]
  · simp [radialLin, LinearMap.transvection.apply, hmul, inner_add_right,
      real_inner_smul_right]
    field_simp
    linear_combination -w.2 * (upper_sphere z.1 hz)

private theorem radial_derivative {z : Cylinder m} (hz : ‖z.1‖ < 1) :
    HasFDerivAt radial (radialLin z).toContinuousLinearMap z := by
  have hf := (ContinuousLinearMap.fst ℝ (Space m) ℝ).hasFDerivAt (x := z)
  have ht := (ContinuousLinearMap.snd ℝ (Space m) ℝ).hasFDerivAt (x := z)
  have hpos : 0 < 1 - ‖z.1‖^2 := by nlinarith [norm_nonneg z.1]
  have hh := (hf.norm_sq.const_sub (1 : ℝ)).sqrt hpos.ne'
  refine (ht.smul (hf.prodMk hh)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  rw [LinearMap.coe_toContinuousLinearMap', radialLin_apply hz]
  apply Prod.ext
  · simp
  · simp [upper, two_smul]
    ring

private theorem radial_inj {T : Set (Space m)} (hT : ∀ y ∈ T, ‖y‖ < 1) :
    InjOn radial (T ×ˢ Ioo (0 : ℝ) 1) := by
  let q : Cylinder m → ℝ := fun x => ‖x.1‖^2 + x.2^2
  have he (z : Cylinder m) (hz : z ∈ T ×ˢ Ioo (0 : ℝ) 1) : q (radial z) = z.2^2 := by
    simp only [q, radial, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      smul_eq_mul, mul_pow, sq_abs]
    rw [← mul_add, upper_sphere z.1 (hT _ hz.1), mul_one]
  intro z hz w hw h
  have hr : z.2 = w.2 := (sq_eq_sq₀ hz.2.1.le hw.2.1.le).mp
    ((he z hz).symm.trans ((congrArg q h).trans (he w hw)))
  have hy : z.2 • z.1 = w.2 • w.1 := congrArg Prod.fst h
  rw [hr] at hy
  exact Prod.ext (smul_right_injective _ hw.2.1.ne' hy) hr

/-- The radial integral cancels the dimension factor in the cone definition
of surface measure. -/
private theorem radial_int (m : ℕ) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ m)) = ((m : ℝ≥0∞) + 1)⁻¹ := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  · simp [integral_pow]
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le _

private theorem radial_volume {T : Set (Space m)} (hm : MeasurableSet T)
    (hT : ∀ y ∈ T, ‖y‖ < 1) :
    volume (radial '' (T ×ˢ Ioo (0 : ℝ) 1)) =
      (∫⁻ y in T, ENNReal.ofReal (1 / |upper y|)) * ((m : ℝ≥0∞) + 1)⁻¹ := by
  have hs := hm.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have : (volume : Measure (Cylinder m)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (f' := fun z => (radialLin z).toContinuousLinearMap)
    (fun z hz => (radial_derivative (hT _ hz.1)).hasFDerivWithinAt) (radial_inj hT)]
  calc
    _ = ∫⁻ z in T ×ˢ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / |upper z.1|) *
        ENNReal.ofReal (z.2 ^ m) := by
      refine setLIntegral_congr_fun hs fun z hz => ?_
      have hr : 0 < z.2 := hz.2.1
      have hy := upper_pos (hT _ hz.1)
      rw [LinearMap.det_toContinuousLinearMap, radialLin_det, abs_mul, abs_inv,
        abs_of_pos (pow_pos hr _), one_div, mul_comm, ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← radial_int]
      exact lintegral_prod_mul (measurable_const.div measurable_upper.abs).ennreal_ofReal.aemeasurable
        (measurable_id.pow_const m).ennreal_ofReal.aemeasurable

variable (e : SphereFrame d)

private theorem norm_point_sq (y : Space (d - 1)) (t : ℝ) :
    ‖e.point (y, t)‖^2 = ‖y‖^2 + t^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_point, real_inner_self_eq_norm_sq, sq t]

/-- Recover the positive square root from a unit vector in the open half-space. -/
private theorem upper_image (s : Set (Space d)) :
    (s ∩ {p | 0 < ⟪p, e.axis⟫}) ∩ Metric.sphere (0 : Space d) 1 =
      e.graph upper '' (e.graph upper ⁻¹' s ∩ {y | ‖y‖ < 1}) := by
  apply Subset.antisymm
  · rintro p ⟨⟨hp, hpos⟩, hn⟩
    obtain ⟨⟨y, t⟩, rfl⟩ : ∃ z, e.point z = p :=
      ⟨WithLp.ofLp (e.symm p), by simp [point]⟩
    change 0 < ⟪e.point (y, t), e.axis⟫ at hpos
    rw [inner_axis] at hpos
    change 0 < t at hpos
    rw [Metric.mem_sphere, dist_zero_right] at hn
    have he := e.norm_point_sq y t
    rw [hn, one_pow] at he
    have ht : upper y = t := by
      rw [upper, show 1 - ‖y‖^2 = t^2 by linarith, Real.sqrt_sq hpos.le]
    have hg : e.graph upper y = e.point (y, t) := by rw [graph, ht]
    exact ⟨y, ⟨show e.graph upper y ∈ s from hg.symm ▸ hp,
      show ‖y‖ < 1 by nlinarith [sq_pos_of_pos hpos]⟩, hg⟩
  · rintro _ ⟨y, ⟨hy, hnorm⟩, rfl⟩
    refine ⟨⟨hy, ?_⟩, ?_⟩
    · change 0 < ⟪e.point (y, upper y), e.axis⟫
      rw [inner_axis]
      exact upper_pos hnorm
    · rw [Metric.mem_sphere, dist_zero_right, graph]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        ((e.norm_point_sq _ _).trans ((upper_sphere y hnorm).trans (one_pow 2).symm))

private theorem point_radial (y : Space (d - 1)) (r : ℝ) :
    e.point (radial (y, r)) = r • e.graph upper y := by
  simp only [point, radial, graph, WithLp.toLp_smul, map_smul]

private theorem cone_image (T : Set (Space (d - 1))) :
    Ioo (0 : ℝ) 1 • (e.graph upper '' T) =
      e.point '' (radial '' (T ×ˢ Ioo (0 : ℝ) 1)) := by
  apply Subset.antisymm
  · rintro _ ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨(y, r), ⟨hy, hr⟩, rfl⟩, e.point_radial y r⟩
  · rintro _ ⟨_, ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨y, hy, rfl⟩, (e.point_radial y r).symm⟩

private theorem point_volume (T : Set (Cylinder (d - 1))) :
    volume (e.point '' T) = volume T := by
  have he : MeasurableEmbedding e.point :=
    e.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Cylinder (d - 1))).measurableEmbedding
  rw [← e.point_preserving.measure_preimage_emb he, he.injective.preimage_image]

/-- The upper-hemisphere formula follows from the cone normalization of
surface measure and the ordinary equal-dimensional change of variables. -/
theorem hemisphere_area : e.HemisphereArea := by
  have hdim : Module.finrank ℝ (Space d) = d - 1 + 1 := by
    rw [← e.toLinearEquiv.finrank_eq, (WithLp.linearEquiv 2 ℝ (Cylinder (d - 1))).finrank_eq]
    simp [Cylinder, Space, Module.finrank_prod]
  unfold HemisphereArea
  refine Measure.ext fun s hs => ?_
  have hm := e.measurable_graph measurable_upper hs
  have hb : MeasurableSet {y : Space (d - 1) | ‖y‖ < 1} :=
    measurableSet_lt measurable_norm measurable_const
  rw [Measure.restrict_apply hs, surface_apply_cone (hs.inter (measurable_positive e.axis)),
    e.upper_image, e.cone_image, e.point_volume, radial_volume (hm.inter hb) (fun _ hy => hy.2),
    Measure.map_apply (e.measurable_graph measurable_upper) hs, capMeasure,
    withDensity_apply _ hm, Measure.restrict_restrict hm, hdim, Nat.cast_add, Nat.cast_one,
    mul_left_comm, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]

end SphereFrame

/-- Charts for all slab directions and offsets with no area input required. -/
theorem chart_input (hd : 2 ≤ d) : ChartInput d :=
  chart_input_of_hemisphere hd (coordinateFrame hd).hemisphere_area

end Gap
end
