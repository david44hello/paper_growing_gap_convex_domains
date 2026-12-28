-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions
public import Gap.SmallCap
public import Gap.CapPair

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ}

def surface (d : ℕ) : Measure (Space d) :=
  (volume : Measure (Space d)).toSphere.map Subtype.val

instance (d : ℕ) : IsFiniteMeasure (surface d) := by
  unfold surface
  infer_instance

theorem surface_norm (d : ℕ) : ∀ᵐ p ∂surface d, ‖p‖ = 1 := by
  unfold surface
  apply (ae_map_iff measurable_subtypeVal.aemeasurable
    (p := fun y : Space d => ‖y‖ = 1) (measurableSet_eq_fun measurable_norm measurable_const)).2
  exact ae_of_all _ fun p => by simp

/-- We use the two entire polar caps, with a uniform margin from tangency. -/
def caps (v : Space d) (τ : ℝ) : Measure (Space d) :=
  (surface d).restrict {p | τ/4 < |⟪p,v⟫|}

instance (v : Space d) (τ : ℝ) : IsFiniteMeasure (caps v τ) := by
  unfold caps
  infer_instance

theorem caps_norm (v : Space d) (τ : ℝ) : ∀ᵐ p ∂caps v τ, ‖p‖ = 1 :=
  ae_restrict_of_ae (surface_norm d)

theorem unit_perp (hd : 2 ≤ d) (v : Space d) :
    ∃ u : Space d, ‖u‖ = 1 ∧ ⟪u,v⟫ = 0 := by
  let f := (innerSL ℝ v).toLinearMap
  obtain ⟨w, hw, hn⟩ : ∃ w, f w = 0 ∧ w ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective f :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Space] at hh
    omega
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [real_inner_smul_left, real_inner_comm, show ⟪v,w⟫ = 0 from hw, mul_zero]

/-- A continuous linear right inverse on the two tangent planes. -/
def RegularPair (p q : Space d) : Prop :=
  ∃ L : Space d →L[ℝ] Space d × Space d, ∀ h,
    ⟪p,(L h).1⟫ = 0 ∧ ⟪q,(L h).2⟫ = 0 ∧ (L h).2 - (L h).1 = h

theorem cap_pair_regular (hd : 2 ≤ d) {v : Space d} (hv : ‖v‖ = 1)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1/4) :
    ∃ p q : Space d, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
      τ/4 < |⟪p,v⟫| ∧ τ/4 < |⟪q,v⟫| ∧ q-p = τ • v ∧ RegularPair p q := by
  obtain ⟨u,hu,ho⟩ := unit_perp hd v
  obtain ⟨p,q,hp,hq,hpv,hqv,hsub,hne,hneg⟩ := cap_centers u v hu hv ho ht ht'
  refine ⟨p,q,hp,hq,?_,?_,hsub,sphere_diff_exists_right_inverse hp hq
    (abs_inner_lt_one_of_ne_of_ne_neg hp hq hne hneg)⟩
  · rw [hpv, abs_of_neg (by linarith)]
    linarith
  · rw [hqv, abs_of_pos (by positivity)]
    linarith

def diffMeasure (μ : Measure (Space d)) : Measure (Space d) :=
  (μ.prod μ).map (fun t => t.2 - t.1)

/-- The uniform submersion input for a compact rotation family of open caps.
The radii and the lower density are chosen before the slab direction. -/
def SubmersionInput (d : ℕ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1/4 →
  (∀ v : Space d, ‖v‖ = 1 → ∃ p q : Space d, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
    τ/4 < |⟪p,v⟫| ∧ τ/4 < |⟪q,v⟫| ∧ q-p = τ • v ∧ RegularPair p q) →
  ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ v : Space d, ‖v‖ = 1 →
    ENNReal.ofReal c • volume.restrict (Metric.ball (τ • v) r) ≤ diffMeasure (caps v τ)

theorem caps_pushforward (hd : 2 ≤ d) (hsub : SubmersionInput d)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1/4) :
    ∃ r c : ℝ, 0 < r ∧ r < τ/2 ∧ 0 < c ∧ ∀ v : Space d, ‖v‖ = 1 →
      ENNReal.ofReal c • volume.restrict (Metric.ball (τ • v) r) ≤ diffMeasure (caps v τ) := by
  obtain ⟨r,c,hr,hc,h⟩ := hsub τ ht ht' (fun _ hv => cap_pair_regular hd hv ht ht')
  refine ⟨min r (τ/4), c, lt_min hr (by positivity),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), hc, fun v hv => ?_⟩
  refine le_trans ?_ (h v hv)
  intro s
  rw [smul_apply, smul_apply]
  exact mul_le_mul_right (Measure.restrict_mono
    (Metric.ball_subset_ball (min_le_left _ _)) le_rfl s) _

end Gap
