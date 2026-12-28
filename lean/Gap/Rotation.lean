-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.CapGeometry

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Gap

variable {d : ℕ}

/-- The analytic input at one fixed direction and threshold. At each regular pair
in the open caps, the pushforward by `(p,q) ↦ q - p` has a local lower bound.
Both constants may depend on the direction, the threshold and the pair. -/
def PointwiseSubmersionAt (v : Space d) (τ : ℝ) : Prop :=
  ∀ p q : Space d, ‖p‖ = 1 → ‖q‖ = 1 →
    τ / 4 < |⟪p, v⟫| → τ / 4 < |⟪q, v⟫| → RegularPair p q →
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ENNReal.ofReal c • volume.restrict (Metric.ball (q - p) r) ≤ diffMeasure (caps v τ)

/-- The ordinary pointwise submersion theorem, with no uniformity in the direction. -/
def PointwiseSubmersionInput (d : ℕ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 4 → ∀ v : Space d, ‖v‖ = 1 → PointwiseSubmersionAt v τ

/-- Surface measure of a test set equals the dimension times the volume swept out
by scaling its unit vectors by all factors strictly between zero and one. -/
theorem surface_apply_cone {s : Set (Space d)} (hs : MeasurableSet s) :
    surface d s = Module.finrank ℝ (Space d) *
      volume (Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere (0 : Space d) 1)) := by
  rw [surface, Measure.map_apply measurable_subtypeVal hs,
    Measure.toSphere_apply' _ (measurable_subtypeVal hs),
    image_preimage_eq_inter_range, Subtype.range_coe]

private theorem preimage_radial (e : Space d ≃ₗᵢ[ℝ] Space d)
    (I : Set ℝ) (s : Set (Space d)) : e ⁻¹' (I • s) = I • (e ⁻¹' s) := by
  have hpre (t : Set (Space d)) : e ⁻¹' t = e.symm '' t :=
    (e.symm.image_eq_preimage_symm t).symm
  simp_rw [hpre, ← image2_smul, image_image2, image2_image_right, map_smul]

/-- An orthogonal map preserves the cone volume defining surface measure.
Using the measurable embedding lets us take preimages of arbitrary cones. -/
theorem surface_measurePreserving (e : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving e (surface d) (surface d) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨he.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply he.measurable hs, surface_apply_cone (he.measurable hs),
    surface_apply_cone hs]
  have h := e.measurePreserving.measure_preimage_emb he
    (Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere (0 : Space d) 1))
  rw [preimage_radial, preimage_inter, e.preimage_sphere, map_zero] at h
  rw [h]

/-- An orthogonal map transports the two polar caps with their restricted measures. -/
theorem caps_measurePreserving (e : Space d ≃ₗᵢ[ℝ] Space d) (v : Space d) (τ : ℝ) :
    MeasurePreserving e (caps v τ) (caps (e v) τ) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hpre : e ⁻¹' {p | τ / 4 < |⟪p, e v⟫|} = {p | τ / 4 < |⟪p, v⟫|} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, e.inner_map_map]
  unfold caps
  rw [← hpre]
  exact (surface_measurePreserving e).restrict_preimage_emb he _

/-- Applying the same linear isometry to both coordinates commutes with subtraction. -/
theorem diffMeasure_map (e : Space d ≃ₗᵢ[ℝ] Space d) (μ : Measure (Space d)) [SFinite μ] :
    (diffMeasure μ).map e = diffMeasure (μ.map e) := by
  have he := e.continuous.measurable
  have hdiff : Measurable (fun t : Space d × Space d => t.2 - t.1) :=
    measurable_snd.sub measurable_fst
  rw [diffMeasure, diffMeasure, Measure.map_prod_map μ μ he he,
    Measure.map_map he hdiff, Measure.map_map hdiff (he.prodMap he)]
  congr 1
  funext t
  exact map_sub e t.2 t.1

/-- The ball, both cap measures and the difference map transform together.
The radius and the lower density are unchanged. -/
theorem caps_domination_map (e : Space d ≃ₗᵢ[ℝ] Space d) {v : Space d} {τ r c : ℝ}
    (h : ENNReal.ofReal c • volume.restrict (Metric.ball (τ • v) r) ≤
      diffMeasure (caps v τ)) :
    ENNReal.ofReal c • volume.restrict (Metric.ball (τ • e v) r) ≤
      diffMeasure (caps (e v) τ) := by
  have hball := e.measurePreserving.restrict_preimage
    (measurableSet_ball (x := e (τ • v)) (ε := r))
  rw [e.isometry.preimage_ball, map_smul] at hball
  have he := e.continuous.measurable
  have hm := Measure.map_mono h he
  rw [Measure.map_smul _ he.aemeasurable, hball.map_eq, diffMeasure_map,
    (caps_measurePreserving e v τ).map_eq] at hm
  exact hm

/-- It suffices to know the pointwise theorem for a single fixed unit axis.
The geometric premise of `SubmersionInput` supplies one regular pair on that axis.
Reflection across the orthogonal complement of the difference of the two axes
then transports its estimate to every unit direction. -/
theorem submersionInput_of_pointwise_at {u : Space d} (hu : ‖u‖ = 1)
    (hlocal : ∀ τ : ℝ, 0 < τ → τ < 1 / 4 → PointwiseSubmersionAt u τ) :
    SubmersionInput d := by
  intro τ ht ht' hpairs
  obtain ⟨p, q, hp, hq, hpu, hqu, hdiff, hreg⟩ := hpairs u hu
  obtain ⟨r, c, hr, hc, h⟩ := hlocal τ ht ht' p q hp hq hpu hqu hreg
  rw [hdiff] at h
  refine ⟨r, c, hr, hc, fun v hv => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : Space d ≃ₗᵢ[ℝ] Space d, e u = v :=
    ⟨_, Submodule.reflection_sub (hu.trans hv.symm)⟩
  rw [← he]
  exact caps_domination_map e h

/-- In the slab dimensions, choose a unit reference axis once. The only analytic
hypothesis is the pointwise lower bound at regular pairs. -/
theorem submersionInput_of_pointwise (hd : 2 ≤ d) (hlocal : PointwiseSubmersionInput d) :
    SubmersionInput d := by
  obtain ⟨u, hu, _⟩ := unit_perp hd 0
  exact submersionInput_of_pointwise_at hu fun τ ht ht' => hlocal τ ht ht' u hu

end Gap
