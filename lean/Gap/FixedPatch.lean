-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis

/-! # Section 7. Tangent half-spaces on a fixed boundary patch

All local errors use Euclidean volume. The boundary measure used for selecting good
points is separate. The inner half-space is open, as in the blow-up statement.

* `tangent_flatness` takes just the two errors at radii twice the chord length
  and once the chord length. The equal halves of the smaller ball are proved here.
* `fixed_boundary_patches` starts with the unit-ball indicator limit and returns
  the finite disjoint pieces. `fixed_patches` accepts a general finite measure
  and the equivalent normalized error limit in the original coordinates.
* `Patch.dilated_inverse`, `Patch.dilated_area_le` and `dilated_partition` give
  the geometric estimates and relative area loss on every positive dilation.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped InnerProductSpace symmDiff ENNReal NNReal Topology

namespace Gap
namespace FixedPatch

noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Volume of the open unit ball in dimension `d`. -/
def unitVol (d : ℕ) : ℝ := volume.real (ball (0 : E d) 1)

theorem unitVol_pos (d : ℕ) : 0 < unitVol d :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : E d) zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem ball_vol (y : E d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball y r) = unitVol d * r ^ d := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume y hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin, mul_comm]
  rfl

/-- The normal points out of the set. -/
def innerHalf (x n : E d) : Set (E d) := {z | ⟪n, z - x⟫_ℝ < 0}

/-- Error before normalization by `t ^ d`. -/
def localError (U : Set (E d)) (x n : E d) (t : ℝ) : ℝ :=
  volume.real (ball x t ∩ (U ∆ innerHalf x n))

/-- The bounding plane is a translate of the kernel of a nonzero functional. -/
theorem ae_off_plane (y : E d) {n : E d} (hn : ‖n‖ = 1) :
    ∀ᵐ z ∂volume, ⟪n, z - y⟫_ℝ ≠ 0 := by
  let K := LinearMap.ker (innerₗ (E d) n)
  have hK : K ≠ ⊤ := by
    intro h
    have hh : n ∈ K := by rw [h]; exact Submodule.mem_top
    change ⟪n, n⟫_ℝ = 0 at hh
    simp [hn] at hh
  rw [ae_iff]
  simp only [not_ne_iff, sub_eq_add_neg]
  change volume ((fun z => z + -y) ⁻¹' (K : Set (E d))) = 0
  rw [measure_preimage_add_right, Measure.addHaar_submodule volume K hK]

/-- Central reflection interchanges the two halves up to a null set. -/
theorem half_ball (y : E d) {n : E d} (hn : ‖n‖ = 1) (r : ℝ) :
    volume.real (ball y r ∩ innerHalf y n) = volume.real (ball y r) / 2 ∧
    volume.real (ball y r \ innerHalf y n) = volume.real (ball y r) / 2 := by
  have heq : volume.real (ball y r \ innerHalf y n) =
      volume.real (ball y r ∩ innerHalf y n) := by
    let A := ball y r ∩ innerHalf y n
    calc
      _ = volume.real (Neg.neg ⁻¹' ((fun w => (y + y) + w) ⁻¹' A)) := by
        apply measureReal_congr
        filter_upwards [ae_off_plane y hn] with z hz
        have h : y + y + -z - y = -(z - y) := by abel
        simp only [A, innerHalf, Set.mem_sdiff, mem_preimage, mem_inter_iff, mem_ofPred_eq,
          mem_ball, dist_eq_norm, h, norm_neg, inner_neg_right, neg_lt_zero, not_lt]
        exact and_congr_right fun _ => ⟨fun hle => hle.lt_of_ne hz.symm, le_of_lt⟩
      _ = _ := by rw [measureReal_def, Measure.measure_preimage_neg, measure_preimage_add]; rfl
  have hm : MeasurableSet (innerHalf y n) := by
    unfold innerHalf
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hs := measureReal_sdiff_add_inter (μ := volume) (s := ball y r) hm measure_ball_lt_top.ne
  constructor <;> linarith

/-- Localized triangle inequality, with no regularity requirement on `U`. -/
theorem error_triangle (U : Set (E d)) (x y n m : E d) {r t s : ℝ}
    (hx : ball y r ⊆ ball x t) (hy : r ≤ s) :
    volume.real (ball y r ∩ (innerHalf x n ∆ innerHalf y m)) ≤
      localError U x n t + localError U y m s := by
  have hfin (a : E d) (b : ℝ) (A : Set (E d)) : volume (ball a b ∩ A) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have h := measureReal_symmDiff_le (ball y r ∩ innerHalf y m)
    (hfin y r (innerHalf x n)) (hfin y r U)
  rw [← inter_symmDiff_distrib_left, ← inter_symmDiff_distrib_left,
    ← inter_symmDiff_distrib_left, symmDiff_comm (innerHalf x n) U] at h
  exact h.trans (add_le_add
    (measureReal_mono (inter_subset_inter hx Subset.rfl) (hfin x t _))
    (measureReal_mono (inter_subset_inter (ball_subset_ball hy) Subset.rfl) (hfin y s _)))

/-- A ball whose radius is smaller than the absolute signed distance to the plane
is entirely inside the open half-space or entirely outside it. -/
theorem one_side {x y n : E d} {r : ℝ} (hn : ‖n‖ = 1)
    (h : r < |⟪n, y - x⟫_ℝ|) :
    ball y r ⊆ innerHalf x n ∨ Disjoint (ball y r) (innerHalf x n) := by
  have hvar (z : E d) (hz : z ∈ ball y r) :
      |⟪n, z - x⟫_ℝ - ⟪n, y - x⟫_ℝ| < r := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
    apply (abs_real_inner_le_norm _ _).trans_lt
    simpa only [hn, one_mul, ← dist_eq_norm] using (mem_ball.mp hz)
  rcases lt_abs.mp h with hpos | hneg
  · right
    refine Set.disjoint_left.mpr ?_
    intro z hz hmem
    change ⟪n, z - x⟫_ℝ < 0 at hmem
    linarith [(abs_lt.mp (hvar z hz)).1]
  · left
    intro z hz
    change ⟪n, z - x⟫_ℝ < 0
    linarith [(abs_lt.mp (hvar z hz)).2]

/-- If the first bounding plane misses the second centre by more than `r`, the
half-spaces disagree on exactly half the ball about that centre. -/
theorem half_disagreement {x y n m : E d} {r : ℝ} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h : r < |⟪n, y - x⟫_ℝ|) :
    volume.real (ball y r ∩ (innerHalf x n ∆ innerHalf y m)) =
      volume.real (ball y r) / 2 := by
  rcases one_side hn h with hin | hout
  · rw [show ball y r ∩ (innerHalf x n ∆ innerHalf y m) =
        ball y r \ innerHalf y m by simp only [Set.symmDiff_def]; grind]
    exact (half_ball y hm r).2
  · rw [show ball y r ∩ (innerHalf x n ∆ innerHalf y m) =
        ball y r ∩ innerHalf y m by
          rw [Set.disjoint_left] at hout
          simp only [Set.symmDiff_def]
          grind]
    exact (half_ball y hm r).1

/-- The exact dimensional threshold in Section 7 is attainable. -/
theorem exists_error_budget (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ε * (2 ^ d + 1) < unitVol d * (β / 2) ^ d / 2 := by
  have hv := unitVol_pos d
  have ha : 0 < (2 : ℝ) ^ d + 1 := by positivity
  obtain ⟨ε, he, he'⟩ := exists_between
    (show 0 < unitVol d * (β / 2) ^ d / 2 / (2 ^ d + 1) by positivity)
  exact ⟨ε, he, (lt_div_iff₀ ha).mp he'⟩

/-- Two-scale version of the chord estimate. Only the errors at `2h` about `x`
and `h` about `y` are used, where `h = dist x y`. -/
theorem tangent_flatness {U : Set (E d)} {x y n m : E d} {β ε : ℝ}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hβ : 0 < β) (hβ' : β ≤ 2)
    (hsmall : ε * (2 ^ d + 1) < unitVol d * (β / 2) ^ d / 2)
    (hx : localError U x n (2 * dist x y) ≤ ε * (2 * dist x y) ^ d)
    (hy : localError U y m (dist x y) ≤ ε * dist x y ^ d) :
    |⟪n, y - x⟫_ℝ| ≤ β * dist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  let h := dist x y
  have hh : 0 < h := dist_pos.mpr hxy
  let r := β / 2 * h
  have hr : 0 < r := by unfold r; positivity
  have hrh : r ≤ h := by
    calc
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right (by linarith : β / 2 ≤ 1) hh.le
      _ = _ := one_mul _
  have hsub : ball y r ⊆ ball x (2 * h) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    apply (dist_triangle z y x).trans_lt
    rw [dist_comm y x]
    change dist z y + h < 2 * h
    linarith
  by_contra! hbad
  have hmiss : r < |⟪n, y - x⟫_ℝ| := by
    apply lt_trans _ hbad
    change β / 2 * h < β * h
    linarith [mul_pos hβ hh]
  have hub := (error_triangle U x y n m hsub hrh).trans (add_le_add hx hy)
  rw [half_disagreement hn hm hmiss, ball_vol y hr] at hub
  apply (not_lt_of_ge hub)
  change ε * (2 * h) ^ d + ε * h ^ d < unitVol d * (β / 2 * h) ^ d / 2
  rw [mul_pow, mul_pow]
  convert mul_lt_mul_of_pos_right hsmall (pow_pos hh d) using 1 <;> ring

/-- Uniform error bound on positive radii below a given cutoff. -/
def GoodAt (U : Set (E d)) (x n : E d) (ε t₀ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < t₀ → localError U x n t ≤ ε * t ^ d

/-- Section 7 in its uniform-cutoff form. -/
theorem tangent_flatness_of_good {U : Set (E d)} {x y n m : E d} {β ε t₀ : ℝ}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hβ : 0 < β) (hβ' : β ≤ 2)
    (hsmall : ε * (2 ^ d + 1) < unitVol d * (β / 2) ^ d / 2)
    (hx : GoodAt U x n ε t₀) (hy : GoodAt U y m ε t₀) (hxy : dist x y < t₀ / 2) :
    |⟪n, y - x⟫_ℝ| ≤ β * dist x y := by
  rcases eq_or_ne x y with h | h
  · simp [h]
  have hp := dist_pos.mpr h
  exact tangent_flatness hn hm hβ hβ' hsmall (hx _ (by positivity) (by linarith))
    (hy _ hp (by linarith))

/-- Orthogonal projection onto the hyperplane perpendicular to a unit vector. -/
def proj (v x : E d) : E d := x - ⟪v, x⟫_ℝ • v

theorem proj_perp {v : E d} (hv : ‖v‖ = 1) (x : E d) :
    ⟪v, proj v x⟫_ℝ = 0 := by
  rw [proj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

theorem proj_dist_sq {v : E d} (hv : ‖v‖ = 1) (x y : E d) :
    dist (proj v x) (proj v y) ^ 2 = dist x y ^ 2 - ⟪v, y - x⟫_ℝ ^ 2 := by
  have h : proj v y - proj v x = (y - x) - ⟪v, y - x⟫_ℝ • v := by
    rw [proj, proj, inner_sub_right, sub_smul]
    abel
  rw [dist_comm (proj v x), dist_comm x, dist_eq_norm, dist_eq_norm, h, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm v (y - x), norm_smul, hv, Real.norm_eq_abs,
    mul_one, sq_abs]
  ring

/-- Replacing the varying normal by one fixed normal costs one further `β`. -/
theorem fixed_normal_chord {x y n v : E d} {β : ℝ}
    (h : |⟪n, y - x⟫_ℝ| ≤ β * dist x y) (hn : dist v n ≤ β) :
    |⟪v, y - x⟫_ℝ| ≤ 2 * β * dist x y := by
  have hu : |⟪v - n, y - x⟫_ℝ| ≤ β * dist x y := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y x]
    exact mul_le_mul_of_nonneg_right hn dist_nonneg
  rw [← sub_add_cancel v n, inner_add_left]
  exact (abs_add_le _ _).trans ((add_le_add hu h).trans_eq (by ring))

/-- The constant is independent of the location and size of the patch. -/
def inverseConstant (β : ℝ) : ℝ≥0 :=
  ⟨(Real.sqrt (1 - 4 * β ^ 2))⁻¹, by positivity⟩

theorem proj_dist_bound {x y v : E d} {β : ℝ} (hv : ‖v‖ = 1)
    (hβ : 0 ≤ β) (hβ' : β < 1 / 2)
    (h : |⟪v, y - x⟫_ℝ| ≤ 2 * β * dist x y) :
    dist x y ≤ (inverseConstant β : ℝ) * dist (proj v x) (proj v y) := by
  have hp : 0 < 1 - 4 * β ^ 2 := by nlinarith
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
  rw [sq_abs] at hs
  apply (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  apply le_of_sq_le_sq _ dist_nonneg
  rw [mul_pow, Real.sq_sqrt hp.le, proj_dist_sq hv]
  nlinarith only [hs]

/-- A piece with the Section 7 chord bound and normals close to `v` admits
a Lipschitz inverse on the projection image. Both inverse identities are included. -/
theorem projection_inverse {N : E d → E d} {v : E d} {S : Set (E d)} {β : ℝ}
    (hv : ‖v‖ = 1) (hβ : 0 ≤ β) (hβ' : β < 1 / 2)
    (hflat : ∀ x ∈ S, ∀ y ∈ S, |⟪N x, y - x⟫_ℝ| ≤ β * dist x y)
    (hnear : ∀ x ∈ S, dist v (N x) ≤ β) :
    ∃ g : E d → E d, LeftInvOn g (proj v) S ∧ RightInvOn g (proj v) (proj v '' S) ∧
      MapsTo g (proj v '' S) S ∧ LipschitzOnWith (inverseConstant β) g (proj v '' S) := by
  have hb : ∀ x ∈ S, ∀ y ∈ S,
      dist x y ≤ (inverseConstant β : ℝ) * dist (proj v x) (proj v y) :=
    fun x hx y hy => proj_dist_bound hv hβ hβ'
      (fixed_normal_chord (hflat x hx y hy) (hnear x hx))
  have hi : InjOn (proj v) S := by
    intro x hx y hy he
    have hh := hb x hx y hy
    rw [he, dist_self, mul_zero] at hh
    exact dist_le_zero.mp hh
  let g := Function.invFunOn (proj v) S
  have hl : LeftInvOn g (proj v) S := hi.leftInvOn_invFunOn
  refine ⟨g, hl, ?_, ?_, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl hx]
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hl hx]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hl hx, hl hy]
    exact hb x hx y hy

/-- At fixed radius the error is measurable in the centre for a measurable
normal field. The product set records the testing point in the second coordinate. -/
theorem measurable_localError {U : Set (E d)} {N : E d → E d}
    (hU : MeasurableSet U) (hN : Measurable N) (t : ℝ) :
    Measurable (fun x => localError U x (N x) t) := by
  let B := {p : E d × E d | dist p.2 p.1 < t}
  let H := {p : E d × E d | ⟪N p.1, p.2 - p.1⟫_ℝ < 0}
  have hb : MeasurableSet B := measurableSet_lt
    (measurable_snd.dist measurable_fst) measurable_const
  have hh : MeasurableSet H := measurableSet_lt
    ((hN.comp measurable_fst).inner (measurable_snd.sub measurable_fst)) measurable_const
  have ha := hb.inter ((measurable_snd hU).symmDiff hh)
  exact (measurable_measure_prodMk_left (ν := volume) ha).ennreal_toReal

/-- Testing positive rational radii suffices. Approach a real radius from
above, using monotonicity of the volume and continuity of the power bound. -/
theorem goodAt_iff_rat {U : Set (E d)} {x n : E d} {ε t₀ : ℝ} :
    GoodAt U x n ε t₀ ↔
      ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < t₀ → localError U x n q ≤ ε * (q : ℝ) ^ d := by
  refine ⟨fun h q => h q, ?_⟩
  intro h t ht ht₀
  by_contra! hbad
  have hc : Continuous (fun r : ℝ => ε * r ^ d) := by fun_prop
  have hev : ∀ᶠ r : ℝ in 𝓝[>] t, ε * r ^ d < localError U x n t :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hbad)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min ht₀ (show t < b from hb))
  have hm : localError U x n t ≤ localError U x n q :=
    measureReal_mono (inter_subset_inter (ball_subset_ball hq.le) Subset.rfl)
      (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  exact (not_lt_of_ge (hm.trans (h q (ht.trans hq) (lt_min_iff.mp hq').1)))
    (hb' ⟨hq, (lt_min_iff.mp hq').2⟩)

theorem measurableSet_goodAt {U : Set (E d)} {N : E d → E d}
    (hU : MeasurableSet U) (hN : Measurable N) (ε t₀ : ℝ) :
    MeasurableSet {x | GoodAt U x (N x) ε t₀} := by
  have he : {x | GoodAt U x (N x) ε t₀} =
      ⋂ q : ℚ, ⋂ (_ : 0 < (q : ℝ)), ⋂ (_ : (q : ℝ) < t₀),
        {x | localError U x (N x) q ≤ ε * (q : ℝ) ^ d} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, goodAt_iff_rat]
  rw [he]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_localError hU hN q) measurable_const

/-- Unit-ball, original-coordinate form of the tangent limit at a single point. -/
def TangentAt (U : Set (E d)) (x n : E d) : Prop :=
  Tendsto (fun t => localError U x n t / t ^ d) (𝓝[>] 0) (𝓝 0)

theorem TangentAt.exists_goodAt {U : Set (E d)} {x n : E d} {ε : ℝ}
    (h : TangentAt U x n) (he : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ GoodAt U x n ε t₀ := by
  obtain ⟨t₀, hp, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.eventually (gt_mem_nhds he))
  refine ⟨t₀, hp, fun t ht' ht₀ => ?_⟩
  exact ((div_lt_iff₀ (pow_pos ht' d)).mp (ht ⟨ht', ht₀⟩)).le

/-- Uniformize on a finite boundary measure `μ`. It can already be restricted to
the reduced boundary. The loss `a` is an absolute measure budget. The two
almost-everywhere inputs are unit length and the tangent limit. -/
theorem uniform_cutoff {U : Set (E d)} {N : E d → E d} (μ : Measure (E d))
    [IsFiniteMeasure μ] (hU : MeasurableSet U) (hN : Measurable N)
    (hunit : ∀ᵐ x ∂μ, ‖N x‖ = 1) (htan : ∀ᵐ x ∂μ, TangentAt U x (N x))
    {ε : ℝ} (he : 0 < ε) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ S : Set (E d), MeasurableSet S ∧ μ Sᶜ < a ∧
      ∀ x ∈ S, ‖N x‖ = 1 ∧ GoodAt U x (N x) ε t₀ := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let S (k : ℕ) := {x | ‖N x‖ = 1} ∩ {x | GoodAt U x (N x) ε (r k)}
  have hm (k : ℕ) : MeasurableSet (S k) :=
    (measurableSet_eq_fun hN.norm measurable_const).inter (measurableSet_goodAt hU hN ε (r k))
  have hanti : Antitone (fun k => (S k)ᶜ) := by
    intro i j hij
    apply compl_subset_compl.mpr
    have hr : r j ≤ r i := by unfold r; gcongr
    rintro x ⟨hx, hx'⟩
    exact ⟨hx, fun t ht ht' => hx' t ht (ht'.trans_le hr)⟩
  have hnull : μ (⋂ k, (S k)ᶜ) = 0 := by
    rw [← compl_iUnion]
    change μ {x | ¬x ∈ ⋃ k, S k} = 0
    rw [← ae_iff]
    filter_upwards [hunit, htan] with x hx hx'
    obtain ⟨t, ht, hgood⟩ := hx'.exists_goodAt he
    obtain ⟨k, hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ht)).exists
    exact mem_iUnion.mpr ⟨k, hx, fun s hs hs' => hgood s hs (hs'.trans hk)⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (hm k).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rw [hnull] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
  exact ⟨r k, by unfold r; positivity, S k, hm k, hk, fun _ hx => hx⟩

/-- Cover the graph of the normal on a bounded set in the product max metric.
Removing all earlier members of the cover keeps both diameter estimates.
Empty pieces are allowed so the indexing type is always a finite interval. -/
theorem partition_by_normals {S : Set (E d)} {N : E d → E d} {ρ σ : ℝ}
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hN : Measurable N)
    (hunit : ∀ x ∈ S, ‖N x‖ = 1) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ k : ℕ, ∃ P : Fin k → Set (E d), (⋃ i, P i) = S ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i, MeasurableSet (P i)) ∧
      ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist x y < ρ ∧ dist (N x) (N y) < σ := by
  let f (x : E d) := (x, N x)
  have hfm : Measurable f := measurable_id.prodMk hN
  have hfb : Bornology.IsBounded (f '' S) := by
    apply (hb.prod (isBounded_sphere (x := (0 : E d)) (r := 1))).subset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, by simpa [f, mem_sphere] using hunit x hx⟩
  let r := min ρ σ / 2
  have hr : 0 < r := half_pos (lt_min hρ hσ)
  obtain ⟨T, -, hfin, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hfb.isCompact_closure hr
  let _ := hfin.fintype
  let k := Fintype.card T
  let e : Fin k ≃ T := (Fintype.equivFin T).symm
  let A (i : Fin k) := S ∩ f ⁻¹' ball (e i).val r
  have hA (i : Fin k) : MeasurableSet (A i) := hS.inter (hfm measurableSet_ball)
  refine ⟨k, disjointed A, ?_, disjoint_disjointed A, ?_, ?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨p, hp, hp'⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem f hx))
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
    exact mem_iUnion.mpr ⟨i, hx, by change f x ∈ ball (e i).val r; rwa [hi]⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hA i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hA j).compl)
  · intro i x hx y hy
    have hx' : dist (f x) (e i).val < r := (disjointed_subset A i hx).2
    have hy' : dist (f y) (e i).val < r := (disjointed_subset A i hy).2
    have hxy := (dist_triangle_right (f x) (f y) (e i).val).trans_lt (add_lt_add hx' hy')
    rw [Prod.dist_eq, show r + r = min ρ σ from add_halves _] at hxy
    exact ⟨(max_lt_iff.mp hxy).1.trans_le (min_le_left _ _),
      (max_lt_iff.mp hxy).2.trans_le (min_le_right _ _)⟩

/-- Geometric conclusions on one piece. The cutoff and error budget are shared
by all pieces. Distances and chord inequalities are pointwise, including at
points that have zero individual surface measure. -/
structure Patch (U : Set (E d)) (N : E d → E d) (β ε t₀ : ℝ) (S : Set (E d)) : Prop where
  measurable : MeasurableSet S
  unit : ∀ x ∈ S, ‖N x‖ = 1
  good : ∀ x ∈ S, GoodAt U x (N x) ε t₀
  close : ∀ x ∈ S, ∀ y ∈ S, dist x y < t₀ / 2 ∧ dist (N x) (N y) < β
  flat : ∀ x ∈ S, ∀ y ∈ S, |⟪N x, y - x⟫_ℝ| ≤ β * dist x y

/-- A normal at any chosen point of a nonempty piece works for projection. -/
theorem Patch.inverse {U S : Set (E d)} {N : E d → E d} {β ε t₀ : ℝ}
    (h : Patch U N β ε t₀ S) (hβ : 0 ≤ β) (hβ' : β < 1 / 2) {p : E d} (hp : p ∈ S) :
    ∃ g : E d → E d, LeftInvOn g (proj (N p)) S ∧
      RightInvOn g (proj (N p)) (proj (N p) '' S) ∧ MapsTo g (proj (N p) '' S) S ∧
      LipschitzOnWith (inverseConstant β) g (proj (N p) '' S) :=
  projection_inverse (h.unit p hp) hβ hβ' h.flat fun x hx => (h.close p hp x hx).2.le

/-- Assemble the finite disjoint pieces of Section 7. Here `B` is a bounded
measurable boundary, `μ` its finite surface measure, and `N` a measurable
extension of the outer normal. No perimeter theory is used after the tangent
limit. The loss is measured inside `B`. -/
theorem fixed_patches {U B : Set (E d)} {N : E d → E d} (μ : Measure (E d))
    [IsFiniteMeasure μ] (hU : MeasurableSet U) (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) (hN : Measurable N)
    (hunit : ∀ᵐ x ∂μ, ‖N x‖ = 1) (htan : ∀ᵐ x ∂μ, TangentAt U x (N x))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ ε t₀ : ℝ, 0 < ε ∧ 0 < t₀ ∧ ε * (2 ^ d + 1) < unitVol d * (β / 2) ^ d / 2 ∧
      ∃ k : ℕ, ∃ P : Fin k → Set (E d), (⋃ i, P i) ⊆ B ∧ μ (B \ ⋃ i, P i) < a ∧
        Pairwise (fun i j => Disjoint (P i) (P j)) ∧ ∀ i, Patch U N β ε t₀ (P i) := by
  obtain ⟨ε, he, hsmall⟩ := exists_error_budget d hβ
  obtain ⟨t₀, ht, S, hs, hloss, hg⟩ := uniform_cutoff μ hU hN hunit htan he ha
  obtain ⟨k, P, hcover, hdisj, hm, hdiam⟩ :=
    partition_by_normals (hB.inter hs) (hb.subset inter_subset_left) hN
      (fun x hx => (hg x hx.2).1) (half_pos ht) hβ
  refine ⟨ε, t₀, he, ht, hsmall, k, P, ?_, ?_, hdisj, ?_⟩
  · rw [hcover]
    exact inter_subset_left
  · rw [hcover]
    exact (measure_mono (show B \ (B ∩ S) ⊆ Sᶜ from
      fun _ hx hs' => hx.2 ⟨hx.1, hs'⟩)).trans_lt hloss
  · intro i
    have hi : P i ⊆ S := (subset_iUnion P i).trans (hcover.le.trans inter_subset_right)
    refine ⟨hm i, fun x hx => (hg x (hi hx)).1, fun x hx => (hg x (hi hx)).2, hdiam i, ?_⟩
    intro x hx y hy
    obtain ⟨hn, hex⟩ := hg x (hi hx)
    obtain ⟨hn', hey⟩ := hg y (hi hy)
    exact tangent_flatness_of_good hn hn' hβ (by linarith) hsmall hex hey
      (hdiam i x hx y hy).1

open scoped Pointwise

/-- The dilation `r (U - x)`, written as a preimage for positive scales. -/
def blowUp (U : Set (E d)) (x : E d) (r : ℝ) : Set (E d) :=
  {z | r⁻¹ • z + x ∈ U}

/-- Unit-ball indicator error in the blown-up coordinates. -/
def blowUpError (U : Set (E d)) (x n : E d) (r : ℝ) : ℝ :=
  volume.real (ball (0 : E d) 1 ∩ (blowUp U x r ∆ innerHalf 0 n))

/-- Translation and dilation convert the blow-up error to the normalized local error. -/
theorem normalized_error_eq (U : Set (E d)) (x n : E d) {t : ℝ} (ht : 0 < t) :
    localError U x n t / t ^ d = blowUpError U x n t⁻¹ := by
  let A := ball (0 : E d) 1 ∩ (blowUp U x t⁻¹ ∆ innerHalf 0 n)
  have hs : ball x t ∩ (U ∆ innerHalf x n) = (fun w => w + -x) ⁻¹' (t • A) := by
    ext w
    rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ ht.ne', ← sub_eq_add_neg]
    have hb : t⁻¹ • (w - x) ∈ ball (0 : E d) 1 ↔ w ∈ ball x t := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht, mul_one, mem_ball, dist_eq_norm]
    have hu : t⁻¹ • (w - x) ∈ blowUp U x t⁻¹ ↔ w ∈ U := by
      simp only [blowUp, mem_ofPred_eq, inv_inv, smul_inv_smul₀ ht.ne', sub_add_cancel]
    have hh : t⁻¹ • (w - x) ∈ innerHalf 0 n ↔ w ∈ innerHalf x n := by
      simp only [innerHalf, mem_ofPred_eq, sub_zero, real_inner_smul_right,
        inv_mul_lt_iff₀ ht, mul_zero]
    simp only [A, mem_inter_iff, mem_symmDiff, hb, hu, hh]
  rw [localError, hs, measureReal_def, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume ht.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
  exact (div_eq_iff (pow_ne_zero d ht.ne')).mpr (mul_comm _ _)

/-- The only convergence input needed from De Giorgi is the unit-ball case
of local convergence in measure for the two indicators. -/
theorem tangentAt_of_blowUp {U : Set (E d)} {x n : E d}
    (h : Tendsto (blowUpError U x n) atTop (𝓝 0)) : TangentAt U x n := by
  apply (h.comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (normalized_error_eq U x n ht).symm

/-- Hausdorff mass of a unit ball in its own dimension, with Mathlib's
normalization. This is kept separate from the volume constant `unitVol`. -/
def hausdorffUnit (n : ℕ) : ℝ≥0∞ := μH[n] (ball (0 : E n) 1)

theorem hausdorffUnit_lt_top (n : ℕ) : hausdorffUnit n < ∞ := by
  simpa only [hausdorffUnit, finrank_euclideanSpace, Fintype.card_fin] using
    (measure_ball_lt_top (μ := μH[Module.finrank ℝ (E n)]) (x := (0 : E n)) (r := 1))

theorem hausdorff_ball {n : ℕ} (z : E n) {a : ℝ} (ha : 0 < a) :
    μH[n] (ball z a) = ENNReal.ofReal (a ^ n) * hausdorffUnit n := by
  simpa only [hausdorffUnit, finrank_euclideanSpace, Fintype.card_fin] using
    (Measure.addHaar_ball_of_pos μH[Module.finrank ℝ (E n)] z ha)

theorem proj_dist_le {v : E d} (hv : ‖v‖ = 1) (x y : E d) :
    dist (proj v x) (proj v y) ≤ dist x y :=
  le_of_sq_le_sq ((proj_dist_sq hv x y).trans_le (sub_le_self _ (sq_nonneg _))) dist_nonneg

/-- The projected ball fits in a ball of the same radius in a Euclidean
space of dimension `d - 1`. Use an orthonormal basis of the kernel to make
both the dimension and the normalization of Hausdorff measure explicit. -/
theorem proj_ball_measure {v : E d} (hv : ‖v‖ = 1) (z : E d) {a : ℝ} (ha : 0 < a) :
    μH[(d - 1 : ℕ)] (proj v '' ball z a) ≤
      ENNReal.ofReal (a ^ (d - 1)) * hausdorffUnit (d - 1) := by
  let L : Module.Dual ℝ (E d) := innerₗ (E d) v
  let K := LinearMap.ker L
  have hL : L ≠ 0 := by
    intro he
    have h : L v = 0 := by rw [he]; rfl
    change ⟪v, v⟫_ℝ = 0 at h
    simp [hv] at h
  have hdim : Module.finrank ℝ K = d - 1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL
    rw [finrank_euclideanSpace, Fintype.card_fin] at h
    change Module.finrank ℝ (LinearMap.ker L) = d - 1
    omega
  let e : K ≃ₗᵢ[ℝ] E (d - 1) :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hdim)).repr
  let F (u : E (d - 1)) : E d := e.symm u
  let p (x : E d) : K := ⟨proj v x, proj_perp hv x⟩
  have hi : Isometry F := by
    intro u w
    exact e.symm.isometry u w
  have hsub : proj v '' ball z a ⊆ F '' ball (e (p z)) a := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨e (p x), ?_, ?_⟩
    · rw [mem_ball, e.isometry.dist_eq]
      exact (proj_dist_le hv x z).trans_lt (mem_ball.mp hx)
    · simp [F, p]
  apply (measure_mono hsub).trans
  rw [hi.hausdorffMeasure_image (Or.inl (by positivity)), hausdorff_ball _ ha]

/-- A dimension-only constant valid simultaneously for `0 ≤ β ≤ 1/4`. -/
def areaConstant (d : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (d - 1) * hausdorffUnit (d - 1)

theorem areaConstant_lt_top (d : ℕ) : areaConstant d < ∞ :=
  ENNReal.mul_lt_top (by finiteness) (hausdorffUnit_lt_top _)

theorem inverseConstant_le_two {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4) :
    inverseConstant β ≤ 2 := by
  have hs : 1 / 2 ≤ Real.sqrt (1 - 4 * β ^ 2) := by
    have h : 0 < 1 - 4 * β ^ 2 := by nlinarith
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt h.le]
    nlinarith
  change (Real.sqrt (1 - 4 * β ^ 2))⁻¹ ≤ (2 : ℝ)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < Real.sqrt (1 - 4 * β ^ 2))]
  linarith

/-- The area estimate uses the inverse on the projected portion of the patch,
with no extension theorem and no measurability assumption on that image. -/
theorem area_le_of_inverse {S : Set (E d)} {v : E d} {g : E d → E d} {β : ℝ}
    (hv : ‖v‖ = 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4)
    (hleft : LeftInvOn g (proj v) S)
    (hlip : LipschitzOnWith (inverseConstant β) g (proj v '' S))
    (z : E d) {a : ℝ} (ha : 0 < a) :
    μH[(d - 1 : ℕ)] (S ∩ ball z a) ≤ areaConstant d * ENNReal.ofReal (a ^ (d - 1)) := by
  let T := proj v '' (S ∩ ball z a)
  have hsub : S ∩ ball z a ⊆ g '' T := fun x hx =>
    ⟨proj v x, mem_image_of_mem (proj v) hx, hleft hx.1⟩
  have ht : LipschitzOnWith 2 g T :=
    (hlip.mono (image_mono inter_subset_left)).weaken (inverseConstant_le_two hβ hβ')
  apply (measure_mono hsub).trans
  apply (ht.hausdorffMeasure_image_le (by positivity)).trans
  have hT : μH[(d - 1 : ℕ)] T ≤ ENNReal.ofReal (a ^ (d - 1)) * hausdorffUnit (d - 1) :=
    (measure_mono (image_mono inter_subset_right)).trans (proj_ball_measure hv z ha)
  apply (mul_le_mul_right hT _).trans
  rw [ENNReal.rpow_natCast, show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by norm_num, areaConstant]
  exact le_of_eq (by ring)

/-- Under dilation use the normal at the original point. Both the chord
bound and the inverse Lipschitz constant are scale independent. -/
theorem Patch.dilated_flat {U S : Set (E d)} {N : E d → E d} {β ε t₀ r : ℝ}
    (h : Patch U N β ε t₀ S) (hr : 0 < r) :
    ∀ x ∈ r • S, ∀ y ∈ r • S, |⟪N (r⁻¹ • x), y - x⟫_ℝ| ≤ β * dist x y := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [inv_smul_smul₀ hr.ne', ← smul_sub, real_inner_smul_right, abs_mul, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hr, mul_left_comm β]
  exact mul_le_mul_of_nonneg_left (h.flat x hx y hy) hr.le

theorem Patch.dilated_inverse {U S : Set (E d)} {N : E d → E d} {β ε t₀ r : ℝ}
    (h : Patch U N β ε t₀ S) (hβ : 0 ≤ β) (hβ' : β < 1 / 2) {p : E d} (hp : p ∈ S)
    (hr : 0 < r) :
    ∃ g : E d → E d, LeftInvOn g (proj (N p)) (r • S) ∧
      RightInvOn g (proj (N p)) (proj (N p) '' (r • S)) ∧
      MapsTo g (proj (N p) '' (r • S)) (r • S) ∧
      LipschitzOnWith (inverseConstant β) g (proj (N p) '' (r • S)) := by
  apply projection_inverse (N := fun x => N (r⁻¹ • x)) (h.unit p hp) hβ hβ' (h.dilated_flat hr)
  rintro _ ⟨x, hx, rfl⟩
  rw [inv_smul_smul₀ hr.ne']
  exact (h.close p hp x hx).2.le

/-- Uniform area growth on every positive dilation of every piece, including
empty pieces. The dimension-only constant is finite by `areaConstant_lt_top`. -/
theorem Patch.dilated_area_le {U S : Set (E d)} {N : E d → E d} {β ε t₀ r : ℝ}
    (h : Patch U N β ε t₀ S) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4) (hr : 0 < r)
    (z : E d) {a : ℝ} (ha : 0 < a) :
    μH[(d - 1 : ℕ)] ((r • S) ∩ ball z a) ≤ areaConstant d * ENNReal.ofReal (a ^ (d - 1)) := by
  rcases S.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · simp [he]
  obtain ⟨g, hl, _, _, hg⟩ := h.dilated_inverse hβ (by linarith) hp hr
  exact area_le_of_inverse (h.unit p hp) hβ hβ' hl hg z ha

theorem Patch.area_le {U S : Set (E d)} {N : E d → E d} {β ε t₀ : ℝ}
    (h : Patch U N β ε t₀ S) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4) (z : E d) {a : ℝ}
    (ha : 0 < a) :
    μH[(d - 1 : ℕ)] (S ∩ ball z a) ≤ areaConstant d * ENNReal.ofReal (a ^ (d - 1)) := by
  simpa only [one_smul] using h.dilated_area_le hβ hβ' (r := 1) zero_lt_one z ha

/-- The unit-ball instance of the paper's local L¹ error, using real indicators. -/
def indicatorError (U : Set (E d)) (x n : E d) (r : ℝ) : ℝ :=
  ∫ z in ball (0 : E d) 1,
    |(blowUp U x r).indicator (fun _ => (1 : ℝ)) z -
      (innerHalf 0 n).indicator (fun _ => (1 : ℝ)) z| ∂volume

theorem indicatorError_eq {U : Set (E d)} (hU : MeasurableSet U) (x n : E d) (r : ℝ) :
    indicatorError U x n r = blowUpError U x n r := by
  let A := blowUp U x r
  let H := innerHalf 0 n
  have hA : MeasurableSet A :=
    (show Measurable (fun z : E d => r⁻¹ • z + x) by fun_prop) hU
  have hH : MeasurableSet H := by
    unfold H innerHalf
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have he : (fun z => |A.indicator (fun _ => (1 : ℝ)) z -
      H.indicator (fun _ => (1 : ℝ)) z|) = (A ∆ H).indicator 1 := by
    funext z
    by_cases ha : z ∈ A <;> by_cases hh : z ∈ H <;>
      simp [Set.indicator, mem_symmDiff, ha, hh]
  change (∫ z in ball (0 : E d) 1, |A.indicator (fun _ => (1 : ℝ)) z -
    H.indicator (fun _ => (1 : ℝ)) z| ∂volume) = volume.real (ball (0 : E d) 1 ∩ (A ∆ H))
  rw [he, integral_indicator_one (hA.symmDiff hH), measureReal_def,
    Measure.restrict_apply' measurableSet_ball, inter_comm]
  rfl

/-- Direct entry point for Section 7, with `β = δ / 4`. The geometric inputs
are a bounded measurable boundary of finite Hausdorff area and a measurable
normal field of unit length almost everywhere on it. The analytic input is
exactly the unit-ball restriction of the De Giorgi indicator limit. The set
`U` need only be measurable. No positivity of the total area is needed. -/
theorem fixed_boundary_patches {U B : Set (E d)} {N : E d → E d}
    (hU : MeasurableSet U) (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hfin : μH[(d - 1 : ℕ)] B < ∞) (hN : Measurable N)
    (hunit : ∀ᵐ x ∂(μH[(d - 1 : ℕ)]).restrict B, ‖N x‖ = 1)
    (hDG : ∀ᵐ x ∂(μH[(d - 1 : ℕ)]).restrict B,
      Tendsto (indicatorError U x (N x)) atTop (𝓝 0))
    {δ η : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hη : 0 < η) :
    ∃ ε t₀ : ℝ, 0 < ε ∧ 0 < t₀ ∧
      ε * (2 ^ d + 1) < unitVol d * (δ / 4 / 2) ^ d / 2 ∧
      ∃ k : ℕ, ∃ P : Fin k → Set (E d), (⋃ i, P i) ⊆ B ∧
        μH[(d - 1 : ℕ)] (B \ ⋃ i, P i) ≤ ENNReal.ofReal η * μH[(d - 1 : ℕ)] B ∧
        Pairwise (fun i j => Disjoint (P i) (P j)) ∧
        ∀ i, Patch U N (δ / 4) ε t₀ (P i) := by
  let μ : Measure (E d) := μH[(d - 1 : ℕ)]
  let _ : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have ht : ∀ᵐ x ∂μ.restrict B, TangentAt U x (N x) := by
    filter_upwards [hDG] with x hx
    apply tangentAt_of_blowUp
    exact hx.congr' (Eventually.of_forall (indicatorError_eq hU x (N x)))
  let a := if μ B = 0 then 1 else ENNReal.ofReal η * μ B
  have ha : 0 < a := by
    unfold a
    split
    · exact zero_lt_one
    · exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη).ne' (by assumption)
  obtain ⟨ε, t₀, he, hpos, hsmall, k, P, hsub, hloss, hd, hp⟩ :=
    fixed_patches (μ.restrict B) hU hB hb hN hunit ht (β := δ / 4)
      (by positivity) (by linarith) ha
  refine ⟨ε, t₀, he, hpos, hsmall, k, P, hsub, ?_, hd, hp⟩
  change μ (B \ ⋃ i, P i) ≤ ENNReal.ofReal η * μ B
  rw [Measure.restrict_apply' hB, inter_eq_self_of_subset_left sdiff_subset] at hloss
  by_cases hzero : μ B = 0
  · exact (measure_mono sdiff_subset).trans (by rw [hzero, mul_zero])
  · simpa only [a, ite_eq_right hzero] using hloss.le

/-- Apply the relative loss estimate to the dilated boundary without changing
the number of pieces or the loss fraction. -/
theorem dilated_partition {k : ℕ} {B : Set (E d)} {P : Fin k → Set (E d)}
    {η r : ℝ} (hr : 0 < r) (hsub : (⋃ i, P i) ⊆ B)
    (hloss : μH[(d - 1 : ℕ)] (B \ ⋃ i, P i) ≤ ENNReal.ofReal η * μH[(d - 1 : ℕ)] B)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (hm : ∀ i, MeasurableSet (P i)) :
    (⋃ i, r • P i) ⊆ r • B ∧
      μH[(d - 1 : ℕ)] ((r • B) \ ⋃ i, r • P i) ≤
        ENNReal.ofReal η * μH[(d - 1 : ℕ)] (r • B) ∧
      Pairwise (fun i j => Disjoint (r • P i) (r • P j)) ∧ ∀ i, MeasurableSet (r • P i) := by
  refine ⟨?_, ?_, ?_, fun i => (hm i).const_smul_of_ne_zero hr.ne'⟩
  · rw [← smul_set_iUnion, smul_set_subset_smul_set_iff₀ hr.ne']
    exact hsub
  · rw [← smul_set_iUnion, ← smul_set_sdiff₀ hr.ne',
      Measure.hausdorffMeasure_smul₀ (by positivity) hr.ne',
      Measure.hausdorffMeasure_smul₀ (by positivity) hr.ne']
    let c : ℝ≥0 := ‖r‖₊ ^ ((d - 1 : ℕ) : ℝ)
    change (c : ℝ≥0∞) * μH[(d - 1 : ℕ)] (B \ ⋃ i, P i) ≤
      ENNReal.ofReal η * ((c : ℝ≥0∞) * μH[(d - 1 : ℕ)] B)
    exact (mul_le_mul_right hloss _).trans_eq (mul_left_comm _ _ _)
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne'] at hx hy
    exact Set.disjoint_left.mp (hd hij) hx hy

end
end FixedPatch
end Gap
