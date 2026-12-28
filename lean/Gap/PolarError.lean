-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis
public import Gap.Reflection
public import Gap.Chords

/-!
# The polar estimate for the convex pairing

We interchange the wall and displacement integrals first. At fixed nonzero
displacement, reflection supplies exactly the normal component needed for
projection along that displacement. Only the resulting radial majorant
needs polar integration. Both convergence and the radial integral are
proved below. The main result is `pairingKernel_polarError_le`.

For an area formula in the original space use `PolarAreaFormula.of_projection`
for a specified projection or `PolarAreaFormula.of_areaFormula` for a general
area theorem. The half-space input can be reduced to one unit normal by
`pairingKernel_halfSpace_of_unit`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace Gap

local notation "X" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {U : Set (X d)} {σ : Measure (X d)} {N : X d → X d}
  {a θ : X d} {C R t c : ℝ} {w b : ℝ → ℝ}

/-! ## The radial integral -/

private theorem polarError_moment (d : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ d / (1 + t) ^ (d + 2)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, t ^ d / (1 + t) ^ (d + 2)) = 1 / ((d : ℝ) + 1) := by
  let F := fun t : ℝ => (t / (1 + t)) ^ (d + 1) / ((d : ℝ) + 1)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t ^ d / (1 + t) ^ (d + 2)) t := by
    intro t ht
    have ht₀ : 0 < 1 + t := by have : 0 ≤ t := ht; positivity
    have h := ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) ht₀.ne').pow (d + 1)
    convert h.div_const ((d : ℝ) + 1) using 1
    simp only [Pi.div_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_pow, pow_add]
    field_simp
    ring
  have ht : Tendsto (fun t : ℝ => t / (1 + t)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, id_eq]
    field_simp
    ring
  have hF : Tendsto F atTop (𝓝 (1 / ((d : ℝ) + 1))) := by
    simpa only [one_pow] using (ht.pow (d + 1)).div_const ((d : ℝ) + 1)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ d / (1 + t) ^ (d + 2) := by
    intro t ht
    have : 0 < t := ht
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hF, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hF]
  simp [F]

/-- The short-chord majorant has an elementary polar integral. The sphere
mass in the polar formula is dimension times unit ball volume. -/
theorem polarError_radial (hd : 2 ≤ d) :
    Integrable (fun z : X d => ‖z‖ / (1 + ‖z‖) ^ (d + 2)) ∧
    (∫ z : X d, ‖z‖ / (1 + ‖z‖) ^ (d + 2)) =
      (d : ℝ) * volume.real (Metric.ball (0 : X d) 1) / (d + 1 : ℝ) := by
  have : Nontrivial (X d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  let f (t : ℝ) := t / (1 + t) ^ (d + 2)
  have h : (fun t : ℝ => t ^ (Module.finrank ℝ (X d) - 1) • f t) =
      (fun t : ℝ => t ^ d / (1 + t) ^ (d + 2)) := by
    ext t
    dsimp [f]
    rw [finrank_euclideanSpace_fin, ← mul_div_assoc,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure (X d)) (f := f), h]
    exact (polarError_moment d).1
  · rw [integral_fun_norm_addHaar (volume : Measure (X d)) f, h,
      (polarError_moment d).2, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
    ring

/-! ## Measurability and absolute convergence -/

/-- Joint measurability follows by integrating the continuous integrand twice. -/
theorem pairingKernel_measurable_polar (hw : Continuous w) (hb : Continuous b) :
    Measurable (fun p : X d × X d =>
      pairingKernel (pairingSphereMeasure (X d)) w b p.1 p.2) := by
  unfold pairingKernel
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  change Continuous (fun p : ((X d × X d) × X d) × X d =>
    pairingIntegrand w b p.1.1.1 p.1.1.2 p.1.2 p.2)
  unfold pairingIntegrand pairingAmplitude pairingFieldAmplitude
  fun_prop

private theorem polarError_integrable (d : ℕ) (C : ℝ) :
    Integrable (fun z : X d => C / (1 + ‖z‖) ^ (d + 2 + 1)) := by
  have h : Integrable (fun z : X d =>
      (1 + ‖z‖) ^ (-((d + 2 + 1 : ℕ) : ℝ))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  convert h.const_mul C using 1
  ext z
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]

/-! ## Transport of the area formula -/

/-- Standard projection data for one direction. The linear coordinates
send the direction to the last axis and preserve the sum of squares.
The area formula on each Borel patch counts *all* heights on the wall,
with absolute Jacobian. No one-sided projection identity is assumed. -/
def PolarAreaFormula (U : Set (X d)) (σ : Measure (X d)) (N : X d → X d)
    (θ : X d) : Prop :=
  ∃ e : X d ≃L[ℝ] (X (d - 1) × ℝ),
    e θ = (0, 1) ∧
    (∀ x, ‖(e x).1‖ ^ 2 + (e x).2 ^ 2 = ‖x‖ ^ 2) ∧
    ∀ S, MeasurableSet S →
      (∫⁻ p in S, ENNReal.ofReal |⟪N (e.symm p), θ⟫_ℝ| ∂σ.map e) =
        ∫⁻ y, (chordFiber (S ∩ frontier (e '' U)) y).encard.toENNReal

/-- An orthonormal frame on the transverse hyperplane gives the projection
needed in the ambient form of the area formula. Its Pythagorean identity
specifies the normalization of transverse volume. -/
theorem exists_polarError_projection (hd : 2 ≤ d) (hθ : ‖θ‖ = 1) :
    ∃ π : X d →ₗ[ℝ] X (d - 1), ∀ x, ‖π x‖ ^ 2 + ⟪θ, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have : Fact (Module.finrank ℝ (X d) = d - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1) hne
  let V := ℝ ∙ θ
  refine ⟨b.repr.toLinearEquiv.toLinearMap.comp Vᗮ.orthogonalProjectionOnto.toLinearMap, ?_⟩
  intro x
  change ‖b.repr (Vᗮ.orthogonalProjectionOnto x)‖ ^ 2 + _ = _
  rw [b.repr.norm_map, Submodule.norm_sq_eq_add_norm_sq_projection x V, add_comm]
  have hproj : ‖V.orthogonalProjectionOnto x‖ ^ 2 = ⟪θ, x⟫_ℝ ^ 2 := by
    change ‖(ℝ ∙ θ).starProjection x‖ ^ 2 = _
    rw [Submodule.starProjection_unit_singleton ℝ hθ, norm_smul, hθ, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [hproj]

/-- A projection in the original space suffices. Here the textbook input
counts points of each fiber in a Borel patch of the frontier. The change
of variables, including equality of the two multiplicities, is proved. -/
theorem PolarAreaFormula.of_projection (hd : 2 ≤ d) (hθ : ‖θ‖ = 1) (hN : Measurable N)
    (π : X d →ₗ[ℝ] X (d - 1)) (hπ : ∀ x, ‖π x‖ ^ 2 + ⟪θ, x⟫_ℝ ^ 2 = ‖x‖ ^ 2)
    (hformula : ∀ S, MeasurableSet S →
      (∫⁻ x in S, ENNReal.ofReal |⟪N x, θ⟫_ℝ| ∂σ) =
        ∫⁻ y, ((S ∩ frontier U) ∩ π ⁻¹' {y}).encard.toENNReal) :
    PolarAreaFormula U σ N θ := by
  let T := π.prod (innerSL ℝ θ).toLinearMap
  have hT (x : X d) : T x = (π x, ⟪θ, x⟫_ℝ) := rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hT, Prod.mk_eq_zero] at hx
    have h := hπ x
    rw [hx.1, hx.2, norm_zero] at h
    exact norm_eq_zero.mp (by nlinarith)
  have hdim : Module.finrank ℝ (X d) = Module.finrank ℝ (X (d - 1) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  let e := (LinearEquiv.ofInjectiveOfFinrankEq T hinj hdim).toContinuousLinearEquiv
  have he (x : X d) : e x = (π x, ⟪θ, x⟫_ℝ) := hT x
  have haxis : e θ = (0, 1) := by
    have h := hπ θ
    rw [real_inner_self_eq_norm_sq, hθ] at h
    have hzero : π θ = 0 := norm_eq_zero.mp (by nlinarith)
    rw [he, hzero, real_inner_self_eq_norm_sq, hθ, one_pow]
  refine ⟨e, haxis, fun x => by rw [he]; exact hπ x, ?_⟩
  intro S hS
  have hj : Measurable (fun p => ⟪N (e.symm p), θ⟫_ℝ) :=
    (hN.comp e.symm.continuous.measurable).inner_const
  rw [setLIntegral_map hS hj.abs.ennreal_ofReal e.continuous.measurable]
  simp only [e.symm_apply_apply]
  rw [hformula _ (e.continuous.measurable hS)]
  apply lintegral_congr
  intro y
  let f := fun s : ℝ => e.symm (y, s)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (e.symm.injective h)
  have hfront : e '' frontier U = frontier (e '' U) := e.toHomeomorph.image_frontier U
  have hIm : (e ⁻¹' S ∩ frontier U) ∩ π ⁻¹' {y} =
      f '' chordFiber (S ∩ frontier (e '' U)) y := by
    ext x
    constructor
    · rintro ⟨⟨hxs, hx⟩, hy⟩
      change π x = y at hy
      have heq : (y, (e x).2) = e x := by rw [he, hy]
      refine ⟨(e x).2, ?_, ?_⟩
      · change (y, (e x).2) ∈ S ∩ frontier (e '' U)
        rw [heq, ← hfront]
        exact ⟨hxs, mem_image_of_mem _ hx⟩
      · unfold f
        rw [heq, e.symm_apply_apply]
    · rintro ⟨s, h, rfl⟩
      change (y, s) ∈ S ∩ frontier (e '' U) at h
      have hfs : e (f s) = (y, s) := e.apply_symm_apply _
      refine ⟨⟨show e (f s) ∈ S by rw [hfs]; exact h.1, ?_⟩, ?_⟩
      · rw [← e.injective.mem_set_image, hfront, hfs]
        exact h.2
      · change π (f s) = y
        rw [he] at hfs
        exact congrArg Prod.fst hfs
  rw [hIm, hf.encard_image]

/-- If the ambient area formula is available for orthogonal projections,
the coordinate data can be constructed for each direction separately.
No measurable choice of coordinates as a function of direction is needed. -/
theorem PolarAreaFormula.of_areaFormula (hd : 2 ≤ d) (hN : Measurable N)
    (hformula : ∀ θ : X d, ‖θ‖ = 1 → ∀ π : X d →ₗ[ℝ] X (d - 1),
      (∀ x, ‖π x‖ ^ 2 + ⟪θ, x⟫_ℝ ^ 2 = ‖x‖ ^ 2) → ∀ S, MeasurableSet S →
        (∫⁻ x in S, ENNReal.ofReal |⟪N x, θ⟫_ℝ| ∂σ) =
          ∫⁻ y, ((S ∩ frontier U) ∩ π ⁻¹' {y}).encard.toENNReal) :
    ∀ θ, ‖θ‖ = 1 → PolarAreaFormula U σ N θ := by
  intro θ hθ
  obtain ⟨π, hπ⟩ := exists_polarError_projection hd hθ
  exact PolarAreaFormula.of_projection hd hθ hN π hπ (hformula θ hθ π hπ)

/-- On the complement of the wall the area formula forces the normal
component to vanish. Taking the coordinate directions and using the unit
length of the normal shows that the measure is carried by the frontier. -/
theorem PolarAreaFormula.ae_frontier (hN : Measurable N) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (harea : ∀ θ, ‖θ‖ = 1 → PolarAreaFormula U σ N θ) :
    ∀ᵐ x ∂σ, x ∈ frontier U := by
  have hvanish (θ : X d) (hθ : ‖θ‖ = 1) :
      ∀ᵐ x ∂σ, x ∉ frontier U → ⟪N x, θ⟫_ℝ = 0 := by
    obtain ⟨e, _, _, hformula⟩ := harea θ hθ
    let S := (frontier (e '' U))ᶜ
    have hS : MeasurableSet S := isClosed_frontier.measurableSet.compl
    have hj : Measurable (fun p => ⟪N (e.symm p), θ⟫_ℝ) :=
      (hN.comp e.symm.continuous.measurable).inner_const
    have h := hformula S hS
    have hempty (y : X (d - 1)) :
        chordFiber (S ∩ frontier (e '' U)) y = ∅ := by
      ext s
      simp [chordFiber, S]
    simp only [hempty, encard_empty, ENat.toENNReal_zero, lintegral_zero] at h
    have hzero := (setLIntegral_eq_zero_iff hS hj.abs.ennreal_ofReal).mp h
    have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    filter_upwards [emb.ae_map_iff.mp hzero] with x hx hfront
    have hmem : e x ∈ S := by
      change e x ∉ frontier (e '' U)
      rw [← show e '' frontier U = frontier (e '' U) from e.toHomeomorph.image_frontier U,
        e.injective.mem_set_image]
      exact hfront
    simpa only [e.symm_apply_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff] using hx hmem
  have hcoord : ∀ᵐ x ∂σ, ∀ i : Fin d, x ∉ frontier U → N x i = 0 := by
    rw [ae_all_iff]
    intro i
    simpa [EuclideanSpace.inner_single_right] using
      hvanish (EuclideanSpace.single i 1) (by simp [EuclideanSpace.single])
  filter_upwards [hunit, hcoord] with x hx hcoordx
  by_contra h
  have hzero : N x = 0 := by ext i; exact hcoordx i h
  simp [hzero] at hx

private theorem polarError_measurableMismatch (ho : IsOpen U) (hN : Measurable N)
    (θ : X d) (t : ℝ) :
    MeasurableSet {x | 0 < ⟪N x, θ⟫_ℝ ∧ x - t • θ ∉ U} := by
  have hj : Measurable (fun x => ⟪N x, θ⟫_ℝ) := hN.inner_const
  have hshift : Continuous (fun x : X d => x - t • θ) := by fun_prop
  exact (measurableSet_lt measurable_const hj).inter (ho.preimage hshift).measurableSet.compl

/-- Pull the weighted short-chord estimate back to the original wall.
The hypotheses on the wall are almost everywhere and the projection
data only concern this one direction. -/
theorem polarError_chord [IsFiniteMeasure σ]
    (hd : 2 ≤ d) (hbounded : Bornology.IsBounded U) (ho : IsOpen U) (hc : Convex ℝ U)
    (hR : 0 < R) (hball : Metric.ball a R ⊆ U)
    (hN : Measurable N) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hwall : ∀ᵐ x ∂σ, x ∈ closure U)
    (hs : ∀ᵐ x ∂σ, ∀ y ∈ U, ⟪N x, y - x⟫_ℝ ≤ 0)
    (hθ : ‖θ‖ = 1) (ht : 0 < t) (harea : PolarAreaFormula U σ N θ) :
    (∫ x in {x | 0 < ⟪N x, θ⟫_ℝ ∧ x - t • θ ∉ U}, ⟪N x, θ⟫_ℝ ∂σ) ≤
      ((d - 1 : ℕ) : ℝ) * σ.real univ * t / (2 * R) := by
  obtain ⟨e, he, hnorm, hformula⟩ := harea
  let V := e '' U
  let j := fun p => ⟪N (e.symm p), θ⟫_ℝ
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hbV : Bornology.IsBounded V :=
    (hbounded.isCompact_closure.image e.continuous).isBounded.subset
      (image_mono subset_closure)
  have hoV : IsOpen V := e.toHomeomorph.isOpenMap U ho
  have hcV : Convex ℝ V := hc.linear_image e.toLinearEquiv.toLinearMap
  have hj : Measurable j := (hN.comp e.symm.continuous.measurable).inner measurable_const
  have hj₁ : ∀ᵐ p ∂σ.map e, j p ≤ 1 := by
    apply emb.ae_map_iff.mpr
    filter_upwards [hunit] with x hx
    simpa [j, hx, hθ] using real_inner_le_norm (N x) θ
  have hwV : ∀ᵐ p ∂σ.map e, p ∈ closure V := by
    apply emb.ae_map_iff.mpr
    exact hwall.mono fun x hx => closure_subset_preimage_closure_image e.continuous hx
  have hballV : ∀ y s, dist y (e a).1 ^ 2 + (s - (e a).2) ^ 2 < R ^ 2 → (y, s) ∈ V := by
    intro y s h
    refine ⟨e.symm (y, s), hball ?_, e.apply_symm_apply _⟩
    rw [Metric.mem_ball, dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hR.le
    rw [← hnorm, map_sub, e.apply_symm_apply, Prod.fst_sub, Prod.snd_sub]
    rwa [dist_eq_norm] at h
  have hsV : ∀ᵐ p ∂σ.map e, ∀ r, (p.1, r) ∈ V → j p * (r - p.2) ≤ 0 := by
    apply emb.ae_map_iff.mpr
    filter_upwards [hs] with x hx
    rintro r ⟨y, hy, hey⟩
    have hyx : y - x = (r - (e x).2) • θ := by
      apply e.injective
      rw [map_sub, hey, map_smul, he]
      ext <;> simp
    have h := hx y hy
    rw [hyx, real_inner_smul_right, mul_comm] at h
    simpa only [j, e.symm_apply_apply] using h
  have hproj := chordProjection_of_areaFormula hbV hoV hcV hj hsV hformula
  have hle := chordMismatch_integral_le (by omega : 1 ≤ d - 1)
    hbV hoV hcV hR hballV ht hj hj₁ hwV hsV hproj
  have hM : MeasurableSet {p | 0 < j p ∧ (p.1, p.2 - t) ∉ V} :=
    (measurableSet_lt measurable_const hj).inter
      (hoV.preimage (show Continuous (fun p : X (d - 1) × ℝ => (p.1, p.2 - t))
        by fun_prop)).measurableSet.compl
  rw [← integral_indicator hM, emb.integral_map,
    map_measureReal_apply emb.measurable MeasurableSet.univ, preimage_univ] at hle
  rw [← integral_indicator (polarError_measurableMismatch ho hN θ t)]
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) hle
  have hshift : ((e x).1, (e x).2 - t) = e (x - t • θ) := by
    rw [map_sub, map_smul, he]
    ext <;> simp
  have iffM : e x ∈ {p | 0 < j p ∧ (p.1, p.2 - t) ∉ V} ↔
      x ∈ {x | 0 < ⟪N x, θ⟫_ℝ ∧ x - t • θ ∉ U} := by
    change (0 < j (e x) ∧ ((e x).1, (e x).2 - t) ∉ V) ↔ _
    rw [hshift, show e (x - t • θ) ∈ V ↔ x - t • θ ∈ U from e.injective.mem_set_image]
    simp only [j, e.symm_apply_apply, mem_ofPred_eq]
  by_cases hx : x ∈ {x | 0 < ⟪N x, θ⟫_ℝ ∧ x - t • θ ∉ U}
  · rw [indicator_of_mem hx, indicator_of_mem (iffM.mpr hx)]
    simp [j]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt iffM.mp hx)]

/-! ## Subtraction of the tangent half-space -/

private theorem polarError_strict (ho : IsOpen U) {x n z : X d} (hn : ‖n‖ = 1)
    (hs : ∀ y ∈ U, ⟪n, y - x⟫_ℝ ≤ 0) (hz : x - z ∈ U) :
    0 < ⟪n, z⟫_ℝ := by
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp ho _ hz
  have hy : x - z + (ε / 2) • n ∈ U := by
    apply hB
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  have h := hs _ hy
  rw [show x - z + (ε / 2) • n - x = (ε / 2) • n - z by abel,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at h
  linarith

private def polarError_difference (U : Set (X d)) (N : X d → X d)
    (L : X d → X d → ℝ) (x z : X d) : ℝ :=
  L (N x) z * U.indicator (fun _ => 1) (x - z) -
    {u | 0 < ⟪N x, u⟫_ℝ}.indicator (L (N x)) z

/-- The decay estimate here is only for the value. It justifies Fubini
for both terms before using a support plane or angular cancellation. -/
private theorem polarError_fubini [IsFiniteMeasure σ] {L : X d → X d → ℝ}
    (ho : IsOpen U) (hN : Measurable N) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hm : Measurable (fun p : X d × X d => L p.1 p.2))
    (hv : ∀ n, ‖n‖ = 1 → ∀ z, |L n z| ≤ C / (1 + ‖z‖) ^ (d + 2 + 1))
    (hc : ∀ n, ‖n‖ = 1 → (∫ z in {z | 0 < ⟪n, z⟫_ℝ}, L n z) = c) :
    (∫ x, ∫ z, L (N x) z * U.indicator (fun _ => 1) (x - z) ∂volume ∂σ) -
      c * σ.real univ = ∫ z, ∫ x, polarError_difference U N L x z ∂σ ∂volume := by
  let K := fun p : X d × X d => L (N p.1) p.2
  have hK : Integrable K (σ.prod volume) := by
    refine ((polarError_integrable d C).comp_snd σ).mono' ?_ ?_
    · exact (hm.comp ((hN.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hunit] with p hp
      rw [Real.norm_eq_abs]
      exact hv _ hp _
  let F := fun p : X d × X d => K p * U.indicator (fun _ => 1) (p.1 - p.2)
  let G := fun p : X d × X d => {u | 0 < ⟪N p.1, u⟫_ℝ}.indicator (L (N p.1)) p.2
  have hF : Integrable F (σ.prod volume) := by
    have hA : MeasurableSet {p : X d × X d | p.1 - p.2 ∈ U} :=
      (ho.preimage (continuous_fst.sub continuous_snd)).measurableSet
    convert hK.indicator hA using 1
    ext p
    by_cases hp : p.1 - p.2 ∈ U <;> simp [F, indicator, hp]
  have hG : Integrable G (σ.prod volume) := by
    have hA : MeasurableSet {p : X d × X d | 0 < ⟪N p.1, p.2⟫_ℝ} :=
      measurableSet_lt measurable_const ((hN.comp measurable_fst).inner measurable_snd)
    convert hK.indicator hA using 1
    ext p
    simp [G, K, indicator]
  have heq : (∫ x, ∫ z, G (x, z) ∂volume ∂σ) = c * σ.real univ := by
    calc
      _ = ∫ _ : X d, c ∂σ := by
        apply integral_congr_ae
        filter_upwards [hunit] with x hx
        have hA : MeasurableSet {z | 0 < ⟪N x, z⟫_ℝ} :=
          measurableSet_lt measurable_const (measurable_id.const_inner (𝕜 := ℝ) (c := N x))
        exact (integral_indicator hA).trans (hc _ hx)
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  rw [← heq]
  change (∫ x, ∫ z, F (x, z) ∂volume ∂σ) - _ = _
  rw [← integral_integral_sub hF hG]
  exact integral_integral_swap (f := polarError_difference U N L) (hF.sub hG)

/-! ## Integration over the wall along a ray -/

private theorem polarError_ray [IsFiniteMeasure σ] {L : X d → X d → ℝ} {A : ℝ}
    (hd : 2 ≤ d) (hbounded : Bornology.IsBounded U) (ho : IsOpen U) (hc : Convex ℝ U)
    (hR : 0 < R) (hball : Metric.ball a R ⊆ U)
    (hN : Measurable N) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hwall : ∀ᵐ x ∂σ, x ∈ closure U)
    (hs : ∀ᵐ x ∂σ, ∀ y ∈ U, ⟪N x, y - x⟫_ℝ ≤ 0)
    (hθ : ‖θ‖ = 1) (ht : 0 < t) (harea : PolarAreaFormula U σ N θ)
    (hang : ∀ n, ‖n‖ = 1 → |L n (t • θ)| ≤ A * |⟪n, θ⟫_ℝ|) :
    ‖∫ x, polarError_difference U N L x (t • θ) ∂σ‖ ≤
      A * (((d - 1 : ℕ) : ℝ) * σ.real univ * t / (2 * R)) := by
  let M := {x | 0 < ⟪N x, θ⟫_ℝ ∧ x - t • θ ∉ U}
  let j := fun x => ⟪N x, θ⟫_ℝ
  have hM : MeasurableSet M := polarError_measurableMismatch ho hN θ t
  have hj : Integrable j σ := by
    have hm : Measurable j := hN.inner_const
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hunit] with x hx
    simpa only [j, Real.norm_eq_abs, hx, hθ, one_mul] using abs_real_inner_le_norm (N x) θ
  have hA : 0 ≤ A := by
    have h := (abs_nonneg _).trans (hang θ hθ)
    simpa [real_inner_self_eq_norm_sq, hθ] using h
  calc
    _ ≤ ∫ x, A * M.indicator j x ∂σ := by
      apply norm_integral_le_of_norm_le ((hj.indicator hM).const_mul A)
      filter_upwards [hunit, hs] with x hx hsx
      let H := {z | 0 < ⟪N x, z⟫_ℝ}
      have hH : t • θ ∈ H ↔ 0 < ⟪N x, θ⟫_ℝ := by
        change 0 < ⟪N x, t • θ⟫_ℝ ↔ _
        rw [real_inner_smul_right, mul_pos_iff_of_pos_left ht]
      unfold polarError_difference
      by_cases hu : x - t • θ ∈ U
      · have hh : t • θ ∈ H := polarError_strict ho hx hsx hu
        have hm : x ∉ M := fun h => h.2 hu
        rw [indicator_of_mem hu, indicator_of_mem hh, indicator_of_notMem hm]
        simp
      · rw [indicator_of_notMem hu]
        by_cases hh : t • θ ∈ H
        · have hp := hH.mp hh
          have hm : x ∈ M := ⟨hp, hu⟩
          rw [indicator_of_mem hh, indicator_of_mem hm, mul_zero, zero_sub, norm_neg,
            Real.norm_eq_abs]
          simpa only [j, abs_of_pos hp] using hang _ hx
        · have hm : x ∉ M := fun h => hh (hH.mpr h.1)
          rw [indicator_of_notMem hh, indicator_of_notMem hm]
          simp
    _ ≤ _ := by
      rw [integral_const_mul, integral_indicator hM]
      exact mul_le_mul_of_nonneg_left
        (polarError_chord hd hbounded ho hc hR hball hN hunit hwall hs hθ ht harea) hA

/-! ## Independence of the reference normal -/

/-- Simultaneously reflect the displacement and both frequencies.
The change of variables uses an isometry and hence works even before
the analytic decay bounds are known. -/
theorem pairingKernel_halfSpace_eq_of_norm_eq (w b : ℝ → ℝ) {n n' : X d}
    (hn : ‖n‖ = ‖n'‖) :
    (∫ z in {z | 0 < ⟪n, z⟫_ℝ}, pairingKernel (pairingSphereMeasure (X d)) w b n z) =
    ∫ z in {z | 0 < ⟪n', z⟫_ℝ}, pairingKernel (pairingSphereMeasure (X d)) w b n' z := by
  let e := normalReflection (n - n')
  have he : e n = n' := Submodule.reflection_sub hn
  have emb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  let μ := pairingSphereMeasure (X d)
  have hμ : MeasurePreserving e μ μ := normalReflection_preserves_pairingSphereMeasure _
  have hinv (z : X d) : pairingKernel μ w b (e n) (e z) = pairingKernel μ w b n z := by
    unfold pairingKernel
    rw [← hμ.integral_comp emb (fun p => ∫ q, pairingIntegrand w b (e n) (e z) p q ∂μ)]
    apply integral_congr_ae
    filter_upwards with p
    rw [← hμ.integral_comp emb (pairingIntegrand w b (e n) (e z) (e p))]
    apply integral_congr_ae
    filter_upwards with q
    dsimp only [pairingIntegrand, pairingAmplitude, pairingFieldAmplitude]
    rw [← map_sub, e.norm_map, e.inner_map_map, e.inner_map_map, e.inner_map_map,
      e.inner_map_map]
  have hpre : e ⁻¹' {z | 0 < ⟪e n, z⟫_ℝ} = {z | 0 < ⟪n, z⟫_ℝ} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, e.inner_map_map]
  rw [← he, ← e.measurePreserving.setIntegral_preimage_emb emb
    (pairingKernel μ w b (e n)) {z | 0 < ⟪e n, z⟫_ℝ}, hpre]
  exact integral_congr_ae (Eventually.of_forall fun z => (hinv z).symm)

/-- A value computed at a single unit normal supplies the `hhalf`
argument of the polar error theorem. -/
theorem pairingKernel_halfSpace_of_unit {n₀ : X d} (hn₀ : ‖n₀‖ = 1)
    (h : c = ∫ z in {z | 0 < ⟪n₀, z⟫_ℝ}, pairingKernel (pairingSphereMeasure (X d)) w b n₀ z) :
    ∀ n : X d, ‖n‖ = 1 → c =
      ∫ z in {z | 0 < ⟪n, z⟫_ℝ}, pairingKernel (pairingSphereMeasure (X d)) w b n z :=
  fun _ hn => h.trans (pairingKernel_halfSpace_eq_of_norm_eq w b (hn₀.trans hn.symm))

/-! ## Equation (4.2) -/

/-- Reflection contributes `2^(d+3) C`, short chords contribute `(d-1)/2`,
and the polar moment contributes `d vol(B₁)/(d+1)`. -/
def polarErrorConstant (d : ℕ) (C : ℝ) : ℝ :=
  2 ^ (d + 2) * C * ((d - 1 : ℕ) : ℝ) *
    ((d : ℝ) * volume.real (Metric.ball (0 : X d) 1) / (d + 1 : ℝ))

theorem polarErrorConstant_nonneg (d : ℕ) (hC : 0 ≤ C) : 0 ≤ polarErrorConstant d C := by
  unfold polarErrorConstant
  positivity

/-- Equation (4.2) for the concrete scalar pairing kernel with polar sphere measure.

The geometric inputs are bounded open convex `U`, an open inball, a finite
wall measure, measurable supporting normals of unit length almost everywhere,
and the ordinary projection area formula. The inball
already gives nonemptiness. The analytic inputs are the continuous profiles
with even `b`, the two uniform bounds of order `d + 3`, and the common
half-space integral. No sign of that integral is needed here. -/
theorem pairingKernel_polarError_le [IsFiniteMeasure σ]
    (hd : 2 ≤ d) (hbounded : Bornology.IsBounded U) (ho : IsOpen U) (hc : Convex ℝ U)
    (hR : 0 < R) (hball : Metric.ball a R ⊆ U)
    (hN : Measurable N) (hunit : ∀ᵐ x ∂σ, ‖N x‖ = 1)
    (hs : ∀ᵐ x ∂σ, ∀ y ∈ U, ⟪N x, y - x⟫_ℝ ≤ 0)
    (harea : ∀ θ, ‖θ‖ = 1 → PolarAreaFormula U σ N θ)
    (hw : Continuous w) (hb : Continuous b) (heven : Function.Even b)
    (hvalue : ∀ n : X d, ‖n‖ = 1 → ∀ z,
      |pairingKernel (pairingSphereMeasure (X d)) w b n z| ≤ C / (1 + ‖z‖) ^ (d + 2 + 1))
    (hderiv : ∀ n : X d, ‖n‖ = 1 → ∀ z,
      ‖fderiv ℝ (pairingKernel (pairingSphereMeasure (X d)) w b n) z‖ ≤
        C / (1 + ‖z‖) ^ (d + 2 + 1))
    (hhalf : ∀ n : X d, ‖n‖ = 1 → c =
      ∫ z in {z | 0 < ⟪n, z⟫_ℝ}, pairingKernel (pairingSphereMeasure (X d)) w b n z) :
    |(∫ x, ∫ z, pairingKernel (pairingSphereMeasure (X d)) w b (N x) z *
        U.indicator (fun _ => 1) (x - z) ∂volume ∂σ) - c * σ.real univ| ≤
      polarErrorConstant d C * σ.real univ / R := by
  let L := pairingKernel (pairingSphereMeasure (X d)) w b
  have hwall : ∀ᵐ x ∂σ, x ∈ closure U :=
    (PolarAreaFormula.ae_frontier hN hunit harea).mono fun _ hx => frontier_subset_closure hx
  let B := 2 ^ (d + 2) * C * ((d - 1 : ℕ) : ℝ) * σ.real univ / R
  have : Nontrivial (X d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  rw [polarError_fubini (L := L) ho hN hunit (pairingKernel_measurable_polar hw hb)
    hvalue (fun n hn => (hhalf n hn).symm), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z : X d, B * (‖z‖ / (1 + ‖z‖) ^ (d + 2)) := by
      apply norm_integral_le_of_norm_le ((polarError_radial hd).1.const_mul B)
      filter_upwards [volume.ae_ne (0 : X d)] with z hz
      let θ : X d := ‖z‖⁻¹ • z
      have hθ : ‖θ‖ = 1 := norm_smul_inv_norm hz
      have ht : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have e : ‖z‖ • θ = z := smul_inv_smul₀ ht.ne' z
      let A := 2 ^ (d + 2 + 1) * C / (1 + ‖z‖) ^ (d + 2)
      have hang : ∀ n, ‖n‖ = 1 → |L n (‖z‖ • θ)| ≤ A * |⟪n, θ⟫_ℝ| := by
        intro n hn
        exact (pairingKernel_angular_decay_polar (m := d + 2) hn hθ ht hw hb heven
          (hvalue n hn) (hderiv n hn)).trans_eq (by unfold A; ring)
      have h := polarError_ray hd hbounded ho hc hR hball hN hunit hwall hs hθ ht
        (harea θ hθ) hang
      rw [e] at h
      exact h.trans_eq (by unfold A B; ring)
    _ = _ := by
      rw [integral_const_mul, (polarError_radial hd).2]
      unfold B polarErrorConstant
      ring

end Gap

end
