-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Rotation

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace Gap

section Submersion

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

/-- A strictly differentiable self-map with onto derivative covers a ball
and expands volume by a bounded factor on every subset of a single patch.
The two inputs from Mathlib are the inverse function theorem and the local
upper estimate in the proof of the change of variables formula. -/
private theorem local_cover_and_volume_bound {g : E → E} {A : E →L[ℝ] E} {a : E}
    (hg : HasStrictFDerivAt g A a) (hsurj : Function.Surjective A)
    {U : Set E} (hU : U ∈ 𝓝 a) :
    ∃ V ⊆ U, ∃ r : ℝ, 0 < r ∧ ball (g a) r ⊆ g '' V ∧
      ∃ m : ℝ≥0, 0 < m ∧ ∀ T ⊆ V, volume (g '' T) ≤ m * volume T := by
  let m : ℝ≥0 := Real.toNNReal |A.det| + 1
  have hm : ENNReal.ofReal |A.det| < m := by
    simp only [m, ENNReal.ofReal, ENNReal.coe_lt_coe, lt_add_iff_pos_right, zero_lt_one]
  obtain ⟨δ, hδ, hpos⟩ :=
    ((addHaar_image_le_mul_of_det_lt volume A hm).and self_mem_nhdsWithin).exists
  obtain ⟨W, hW, happrox⟩ := hg.approximates_deriv_on_nhds (Or.inr hpos)
  have hcov : g '' (W ∩ U) ∈ 𝓝 (g a) := by
    rw [← hg.map_nhds_eq_of_surj (A.range_eq_top_of_surjective hsurj)]
    exact image_mem_map (inter_mem hW hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcov
  exact ⟨W ∩ U, inter_subset_right, r, hr, hball, m, by unfold m; positivity,
    fun T hT => hδ T g (happrox.mono_set (hT.trans inter_subset_left))⟩

/-- Local lower bound for a pushforward of restricted Haar volume. The only
differential hypothesis is a strict derivative with a linear right inverse.

Use the square map `(x,y) ↦ (f y, y + L x)`. Its derivative is invertible.
Cutting its image ball in the first factor by a test set leaves the full
second ball. The corresponding source lies in a bounded cylinder over the
preimage of the test set. The two product volumes give the lower bound. -/
theorem volume_domination_of_rightInverse {f : E → F} {D : E →L[ℝ] F} {a : E}
    (hf : Measurable f) (hd : HasStrictFDerivAt f D a)
    (L : F →L[ℝ] E) (hL : ∀ x, D (L x) = x)
    {U : Set E} (hU : U ∈ 𝓝 a) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ENNReal.ofReal c • volume.restrict (ball (f a) r) ≤ (volume.restrict U).map f := by
  let g : F × E → F × E := fun z => (f z.2, z.2 + L z.1)
  let P := ContinuousLinearMap.fst ℝ F E
  let Q := ContinuousLinearMap.snd ℝ F E
  let A := (D.comp Q).prod (Q + L.comp P)
  have hg : HasStrictFDerivAt g A (0, a) :=
    (hd.comp (0, a) hasStrictFDerivAt_snd).prodMk
      (hasStrictFDerivAt_snd.add (L.hasStrictFDerivAt.comp (0, a) hasStrictFDerivAt_fst))
  have hA : Function.Surjective A := by
    rintro ⟨t, z⟩
    refine ⟨(D z - t, z - L (D z - t)), ?_⟩
    change (D (z - L (D z - t)), z - L (D z - t) + L (D z - t)) = (t, z)
    rw [map_sub, hL, sub_sub_cancel, sub_add_cancel]
  let : Measure.IsAddHaarMeasure (volume : Measure (F × E)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨V, hV, r, hr, hcov, m, hm, hbound⟩ := local_cover_and_volume_bound hg hA
    (prod_mem_nhds (ball_mem_nhds (0 : F) zero_lt_one) hU)
  have hcenter : g (0, a) = (f a, a) := by simp [g]
  rw [hcenter, ← ball_prod_same] at hcov
  -- The image contains a product with second volume b. The source costs
  -- at most the first unit ball volume times the expansion bound m.
  let b := volume (ball a r)
  let k := (m : ℝ≥0∞) * volume (ball (0 : F) 1)
  have hb : 0 < b := measure_ball_pos volume a hr
  have hk : 0 < k := ENNReal.mul_pos_iff.mpr
    ⟨by exact_mod_cast hm, measure_ball_pos volume _ zero_lt_one⟩
  have hkt : k ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_ne_top
  have hct : b / k ≠ ∞ := ENNReal.div_ne_top measure_ball_ne_top hk.ne'
  refine ⟨r, (b / k).toReal, hr, ENNReal.toReal_pos (ENNReal.div_pos hb.ne' hkt).ne' hct,
    Measure.le_iff.mpr ?_⟩
  intro S hS
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_toReal hct,
    Measure.restrict_apply hS, Measure.map_apply hf hS, Measure.restrict_apply (hf hS)]
  let T := V ∩ Prod.snd ⁻¹' (f ⁻¹' S)
  have htarget : (S ∩ ball (f a) r) ×ˢ ball a r ⊆ g '' T := by
    rintro ⟨t, z⟩ ⟨⟨ht, ht'⟩, hz⟩
    obtain ⟨w, hw, he⟩ := hcov (show (t, z) ∈ ball (f a) r ×ˢ ball a r from ⟨ht', hz⟩)
    refine ⟨w, ⟨hw, ?_⟩, he⟩
    change f w.2 ∈ S
    exact (show f w.2 = t from congrArg Prod.fst he).symm ▸ ht
  have hsource : T ⊆ ball (0 : F) 1 ×ˢ (f ⁻¹' S ∩ U) :=
    fun _ hw => ⟨(hV hw.1).1, hw.2, (hV hw.1).2⟩
  -- Compare the two rectangles before dividing by k. No measurability
  -- of the intermediate patch T or its image is needed.
  have h := (measure_mono (μ := volume) htarget).trans ((hbound T inter_subset_left).trans
    (mul_le_mul_right (measure_mono hsource) (m : ℝ≥0∞)))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod] at h
  rw [mul_comm (b / k), ← mul_div_assoc, ENNReal.div_le_iff hk.ne' hkt]
  unfold k b
  exact h.trans_eq (by ac_rfl)

end Submersion

section Radial

variable {d : ℕ}

/-- We work at half radius so that a whole neighborhood belongs to the
truncated cone. A tangent displacement scaled by the same factor is sent
to the original displacement by the derivative of normalization. -/
private theorem radial_derivative {p : Space d} (hp : ‖p‖ = 1) :
    ∃ D : Space d →L[ℝ] Space d,
      HasStrictFDerivAt NormedSpace.normalize D ((1 / 2 : ℝ) • p) ∧
      ∀ w, ⟪p, w⟫ = 0 → D ((1 / 2 : ℝ) • w) = w := by
  let x := (1 / 2 : ℝ) • p
  have hx : ‖x‖ = 1 / 2 := by norm_num [x, norm_smul, hp]
  have hn := (hasStrictFDerivAt_norm_sq x).sqrt (by rw [hx]; norm_num)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hn
  have hi := (hasStrictDerivAt_inv (show ‖x‖ ≠ 0 by rw [hx]; norm_num)).comp_hasStrictFDerivAt x hn
  refine ⟨_, hi.smul (hasStrictFDerivAt_id x), ?_⟩
  intro w hw
  simp only [Function.comp_apply, hx]
  norm_num [x, hw, smul_smul]

private theorem normalize_half {p : Space d} (hp : ‖p‖ = 1) :
    NormedSpace.normalize ((1 / 2 : ℝ) • p) = p := by
  rw [NormedSpace.normalize_smul_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    NormedSpace.normalize_eq_self_of_norm_eq_one hp]

private theorem measurable_normalize_space :
    Measurable (NormedSpace.normalize : Space d → Space d) :=
  measurable_id.norm.inv.smul measurable_id

/-- Ambient vectors of length strictly between zero and one that point
into the caps. -/
private def liftedCaps (v : Space d) (τ : ℝ) : Set (Space d) :=
  {x | ‖x‖ ∈ Ioo (0 : ℝ) 1 ∧ τ / 4 < |⟪NormedSpace.normalize x, v⟫|}

private theorem liftedCaps_mem_nhds {v p : Space d} {τ : ℝ}
    (hp : ‖p‖ = 1) (hpv : τ / 4 < |⟪p, v⟫|) :
    liftedCaps v τ ∈ 𝓝 ((1 / 2 : ℝ) • p) := by
  obtain ⟨_, hD, _⟩ := radial_derivative hp
  have hn : Ioo (0 : ℝ) 1 ∈ 𝓝 ‖(1 / 2 : ℝ) • p‖ :=
    Ioo_mem_nhds (by norm_num [norm_smul, hp]) (by norm_num [norm_smul, hp])
  have hv : Ioi (τ / 4) ∈ 𝓝 |⟪NormedSpace.normalize ((1 / 2 : ℝ) • p), v⟫| := by
    rw [normalize_half hp]
    exact Ioi_mem_nhds hpv
  exact inter_mem (continuous_norm.continuousAt.preimage_mem_nhds hn)
    ((hD.continuousAt.inner continuousAt_const).abs.preimage_mem_nhds hv)

/-- The cone formula in `Rotation` includes a dimension factor. Since a
unit vector exists at the application, that factor is at least one. -/
private theorem map_liftedCaps_le (v : Space d) (τ : ℝ)
    (hd : 0 < Module.finrank ℝ (Space d)) :
    (volume.restrict (liftedCaps v τ)).map NormedSpace.normalize ≤ caps v τ := by
  apply Measure.le_iff.mpr
  intro S hS
  have hm := measurable_normalize_space (d := d)
  have hcap : MeasurableSet {p : Space d | τ / 4 < |⟪p, v⟫|} :=
    measurableSet_lt measurable_const (measurable_id.inner_const (c := v)).abs
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), caps,
    Measure.restrict_apply hS, surface_apply_cone (hS.inter hcap)]
  have hdim : (1 : ℝ≥0∞) ≤ Module.finrank ℝ (Space d) := by
    exact_mod_cast Nat.succ_le_of_lt hd
  refine le_trans (measure_mono ?_) (le_mul_of_one_le_left' hdim)
  rintro x ⟨hx, hxlen, hxcap⟩
  refine ⟨‖x‖, hxlen, NormedSpace.normalize x, ⟨⟨hx, hxcap⟩, ?_⟩,
    NormedSpace.norm_smul_normalize x⟩
  rw [mem_sphere, dist_zero_right]
  exact NormedSpace.norm_normalize (norm_pos_iff.mp hxlen.1)

private noncomputable def radialDiff (z : Space d × Space d) : Space d :=
  NormedSpace.normalize z.2 - NormedSpace.normalize z.1

private theorem measurable_radialDiff : Measurable (radialDiff (d := d)) :=
  (measurable_normalize_space.comp measurable_snd).sub
    (measurable_normalize_space.comp measurable_fst)

/-- Normalizing both entries and taking their difference factors through
the two separate radial pushforwards. -/
private theorem radialDiff_map_le (v : Space d) (τ : ℝ)
    (hd : 0 < Module.finrank ℝ (Space d)) :
    (volume.restrict (liftedCaps v τ ×ˢ liftedCaps v τ)).map radialDiff ≤
      diffMeasure (caps v τ) := by
  have hn := measurable_normalize_space (d := d)
  have h := map_liftedCaps_le v τ hd
  have hsub : Measurable (fun z : Space d × Space d => z.2 - z.1) :=
    measurable_snd.sub measurable_fst
  have hm := Measure.map_mono (Measure.prod_mono h h) hsub
  rw [Measure.map_prod_map _ _ hn hn, Measure.map_map hsub (hn.prodMap hn),
    Measure.prod_restrict] at hm
  exact hm

/-- At unit vectors the right inverse from `RegularPair` takes
values in the tangent planes, so multiplying it by one half compensates
exactly for normalization at half radius. -/
private theorem radialDiff_regular {p q : Space d} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hreg : RegularPair p q) :
    ∃ D : (Space d × Space d) →L[ℝ] Space d,
      HasStrictFDerivAt radialDiff D ((1 / 2 : ℝ) • p, (1 / 2 : ℝ) • q) ∧
      ∃ L : Space d →L[ℝ] Space d × Space d, ∀ x, D (L x) = x := by
  obtain ⟨Dp, hpD, hpT⟩ := radial_derivative hp
  obtain ⟨Dq, hqD, hqT⟩ := radial_derivative hq
  obtain ⟨L, hL⟩ := hreg
  let a := ((1 / 2 : ℝ) • p, (1 / 2 : ℝ) • q)
  refine ⟨_, (hqD.comp a hasStrictFDerivAt_snd).sub (hpD.comp a hasStrictFDerivAt_fst),
    (1 / 2 : ℝ) • L, ?_⟩
  intro x
  obtain ⟨hpx, hqx, hx⟩ := hL x
  change Dq ((1 / 2 : ℝ) • (L x).2) - Dp ((1 / 2 : ℝ) • (L x).1) = x
  rw [hpT _ hpx, hqT _ hqx, hx]

/-- Section 5, local estimate at any regular pair in the open caps.
The constants may depend on the pair. Neither a unit direction nor a
smallness hypothesis on the threshold is needed for this step. -/
theorem pointwiseSubmersionAt (v : Space d) (τ : ℝ) : PointwiseSubmersionAt v τ := by
  intro p q hp hq hpv hqv hreg
  have hd : 0 < Module.finrank ℝ (Space d) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨p, norm_ne_zero_iff.mp (hp ▸ one_ne_zero)⟩
  obtain ⟨D, hD, L, hL⟩ := radialDiff_regular hp hq hreg
  let : Measure.IsAddHaarMeasure (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨r, c, hr, hc, h⟩ := volume_domination_of_rightInverse measurable_radialDiff
    hD L hL (prod_mem_nhds (liftedCaps_mem_nhds hp hpv) (liftedCaps_mem_nhds hq hqv))
  have heq : radialDiff ((1 / 2 : ℝ) • p, (1 / 2 : ℝ) • q) = q - p := by
    simp only [radialDiff, normalize_half hp, normalize_half hq]
  rw [heq] at h
  exact ⟨r, c, hr, hc, h.trans (radialDiff_map_le v τ hd)⟩

/-- The analytic input of `Rotation`, proved using only Mathlib and the
definitions and cone formula from the imported modules. -/
theorem pointwiseSubmersionInput (d : ℕ) : PointwiseSubmersionInput d :=
  fun τ _ _ v _ => pointwiseSubmersionAt v τ

/-- Uniformity in the direction follows from the rotation argument. -/
theorem submersionInput (hd : 2 ≤ d) : SubmersionInput d :=
  submersionInput_of_pointwise hd (pointwiseSubmersionInput d)

end Radial

end Gap
