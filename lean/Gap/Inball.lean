-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Convex

/-!
# Inballs and equilibria of contact normals

The distance to the complement gives a maximal inscribed open ball. Open convex
separation identifies ball containment with a lower bound on every directional
support. A second separation, applied to the active normals, would improve that
bound in all directions at once.
-/

@[expose] public section
open Set Metric
open scoped RealInnerProductSpace
namespace Gap

variable {d : ℕ} {U : Set (Space d)}

namespace Inball

/-- Carathéodory's finite combination reindexed for the contact data. -/
private theorem small_combination {S : Set (Space d)} {x : Space d}
    (hx : x ∈ convexHull ℝ S) :
    ∃ m ≤ d + 1, ∃ (z : Fin m → Space d) (w : Fin m → ℝ),
      (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι, hι, z, w, hz, hind, hw, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let e := (Fintype.equivFin ι).symm
  have hdim : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hcard : Fintype.card ι ≤ d + 1 :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right
      ((vectorSpan ℝ (range z)).finrank_le.trans_eq hdim) 1)
  exact ⟨_, hcard, z ∘ e, w ∘ e, fun i => hz (mem_range_self _),
    fun i => (hw _).le, (e.sum_comp w).trans hsum,
    (e.sum_comp (fun i => w i • z i)).trans heq⟩

/-- The convex hull is a finite union over m ≤ d + 1 of compact images.
For each m, the domain of the averaging map consists of m points of S
and m nonnegative weights with sum one. -/
private theorem compact_hull {S : Set (Space d)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let weights (m : ℕ) := Icc (0 : Fin m → ℝ) 1 ∩ {w | ∑ i, w i = 1}
  let tuples (m : ℕ) := (univ : Set (Fin m)).pi fun _ => S
  let avg (m : ℕ) (p : (Fin m → Space d) × (Fin m → ℝ)) :=
    ∑ i, p.2 i • p.1 i
  have heq : convexHull ℝ S = ⋃ m ≤ d + 1, avg m '' (tuples m ×ˢ weights m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm, z, w, hz, hw, hsum, hcomb⟩ := small_combination hx
      refine mem_iUnion₂.mpr ⟨m, hm, (z, w), ⟨fun i _ => hz i, ⟨⟨hw, ?_⟩, hsum⟩⟩, hcomb⟩
      intro i
      exact (Finset.single_le_sum (f := w) (fun j _ => hw j)
        (Finset.mem_univ i)).trans_eq hsum
    · intro hx
      obtain ⟨m, _, ⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ := mem_iUnion₂.mp hx
      exact (convex_convexHull ℝ S).sum_mem (w := w) (z := z)
        (fun i _ => hw.1.1 i) hw.2 (fun i _ => subset_convexHull ℝ S (hz i trivial))
  rw [heq]
  refine (finite_le_nat (d + 1)).isCompact_biUnion fun m _ => ?_
  have ht : IsCompact (tuples m) := isCompact_univ_pi fun _ => hS
  have hw : IsCompact (weights m) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  exact (ht.prod hw).image (by unfold avg; fun_prop)

/-- Positive dimension and boundedness ensure that the complement is nonempty.
Maximize distance to it over the compact closure. Openness gives a positive
competitor, and every positive-radius competitor has center in U. -/
private theorem largest_ball (hd : 2 ≤ d) (hU : Domain U) :
    ∃ (x : Space d) (r : ℝ), 0 < r ∧ ball x r ⊆ U ∧
      ∀ (z : Space d) (s : ℝ), ball z s ⊆ U → s ≤ r := by
  let : NeZero d := ⟨by omega⟩
  have hne : Uᶜ.Nonempty := by
    rw [nonempty_compl]
    exact fun h => NormedSpace.unbounded_univ ℝ (Space d) (h ▸ hU.bounded)
  obtain ⟨a, ha⟩ := hU.nonempty
  obtain ⟨x, _, hx⟩ := hU.bounded.isCompact_closure.exists_isMaxOn
    ⟨a, subset_closure ha⟩ (continuous_infDist_pt Uᶜ).continuousOn
  have ha' : 0 < infDist a Uᶜ :=
    (hU.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr ha)
  have hr : 0 < infDist x Uᶜ := ha'.trans_le (hx (subset_closure ha))
  refine ⟨x, _, hr, ball_infDist_compl_subset, ?_⟩
  intro z s hs
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hs0.trans hr.le
  refine le_trans ((le_infDist hne).mpr ?_) (hx (subset_closure (hs (mem_ball_self hs0))))
  exact fun y hy => le_of_not_gt fun h => hy (hs (mem_ball'.mpr h))

/-- The open-set separation theorem applies even when z is on the boundary.
The representing vector is nonzero since U contains a point. Normalization
preserves the inequality, which extends weakly to the closure. -/
private theorem separating_unit (hU : Domain U) (hc : Convex ℝ U)
    {z : Space d} (hz : z ∉ U) :
    ∃ n : Space d, ‖n‖ = 1 ∧ ∀ y ∈ closure U, ⟪n, y⟫ ≤ ⟪n, z⟫ := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc hU.isOpen hz
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
  have hlt (y) (hy : y ∈ U) : ⟪v, y⟫ < ⟪v, z⟫ := by
    simpa only [v, InnerProductSpace.toDual_symm_apply] using hf y hy
  have hv : v ≠ 0 := by
    obtain ⟨a, ha⟩ := hU.nonempty
    intro heq
    simpa [heq] using hlt a ha
  let n := NormedSpace.normalize v
  refine ⟨n, NormedSpace.norm_normalize hv, ?_⟩
  have hclosed : IsClosed {y | ⟪n, y⟫ ≤ ⟪n, z⟫} :=
    isClosed_le (by fun_prop) continuous_const
  have hsub : U ⊆ {y | ⟪n, y⟫ ≤ ⟪n, z⟫} := by
    intro y hy
    change ⟪‖v‖⁻¹ • v, y⟫ ≤ ⟪‖v‖⁻¹ • v, z⟫
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hlt y hy).le (by positivity)
  exact fun _ hy => closure_minimal hsub hclosed hy

/-- For a unit normal n, the support of U relative to x is at least r
exactly when some point of the compact closure has projection at least r.
Requiring this in every direction is equivalent to containment of the open
ball. The forward implication uses its radial endpoints in the closure. -/
private theorem ball_iff_support (hU : Domain U) (hc : Convex ℝ U)
    {x : Space d} {r : ℝ} (hr : 0 < r) :
    ball x r ⊆ U ↔ ∀ n : Space d, ‖n‖ = 1 →
      ∃ y ∈ closure U, r ≤ ⟪n, y - x⟫ := by
  constructor
  · intro hb n hn
    refine ⟨x + r • n, closure_mono hb ?_, ?_⟩
    · rw [closure_ball x hr.ne', mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
    · rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hn, one_pow, mul_one]
  · intro hs z hz
    by_contra hzu
    obtain ⟨n, hn, hsep⟩ := separating_unit hU hc hzu
    obtain ⟨y, hy, hproj⟩ := hs n hn
    apply (not_lt_of_ge hproj)
    calc
      ⟪n, y - x⟫ ≤ ⟪n, z - x⟫ := by
        rw [inner_sub_right, inner_sub_right]
        exact sub_le_sub (hsep y hy) le_rfl
      _ ≤ ‖n‖ * ‖z - x‖ := real_inner_le_norm _ _
      _ < r := by rwa [hn, one_mul, ← dist_eq_norm]

/-- Active normals at an inscribed ball. Containment gives the opposite
support bound, so every such normal attains the minimal support r. -/
private noncomputable def active (U : Set (Space d)) (x : Space d) (r : ℝ) :
    Set (Space d) :=
  sphere 0 1 ∩ ⋂ y ∈ closure U, {n | ⟪n, y - x⟫ ≤ r}

private theorem compact_active (U : Set (Space d)) (x : Space d) (r : ℝ) :
    IsCompact (active U x r) :=
  (isCompact_sphere _ _).inter_right (isClosed_biInter fun _ _ =>
    isClosed_le (by fun_prop) continuous_const)

/-- Suppose every active normal has projection greater than b in direction v.
Moving the center by -t • v increases support in those directions by more
than t * b. Every other direction has strict slack at t = 0. The tube lemma
makes one positive step work for the whole sphere. -/
private theorem improve (hU : Domain U) (hc : Convex ℝ U)
    {x : Space d} {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ U)
    (v : Space d) {b : ℝ} (hbpos : 0 < b)
    (hv : ∀ n ∈ active U x r, b < ⟪n, v⟫) :
    ∃ (z : Space d) (s : ℝ), r < s ∧ ball z s ⊆ U := by
  let W : Set (ℝ × Space d) :=
    {p | b < ⟪p.2, v⟫} ∪ ⋃ y ∈ closure U,
      {p | r + p.1 * b < ⟪p.2, y - x⟫ + p.1 * ⟪p.2, v⟫}
  have hopen : IsOpen W := by
    refine (isOpen_lt continuous_const (by fun_prop)).union ?_
    exact isOpen_biUnion fun _ _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hzero : ({0} : Set ℝ) ×ˢ sphere (0 : Space d) 1 ⊆ W := by
    rintro ⟨t, n⟩ ⟨ht, hn⟩
    change t = 0 at ht
    subst t
    by_cases h : b < ⟪n, v⟫
    · exact Or.inl h
    · right
      by_contra hfail
      apply h
      refine hv n ⟨hn, mem_iInter₂.mpr ?_⟩
      intro y hy
      change ⟪n, y - x⟫ ≤ r
      refine le_of_not_gt fun hgt => hfail (mem_iUnion₂.mpr ⟨y, hy, ?_⟩)
      simpa using hgt
  obtain ⟨I, V, hI, _, h0, hV, hW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hopen hzero
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hI 0 (h0 (mem_singleton _))
  obtain ⟨t, ht, htε⟩ := exists_between hε
  have htI : t ∈ I := hsub (by simpa [Real.dist_eq, abs_of_pos ht] using htε)
  have hinc := lt_add_of_pos_right r (mul_pos ht hbpos)
  refine ⟨x - t • v, r + t * b, hinc, (ball_iff_support hU hc (hr.trans hinc)).mpr ?_⟩
  intro n hn
  have hnV : n ∈ V := hV (by simpa using hn)
  have hshift (y : Space d) :
      ⟪n, y - (x - t • v)⟫ = ⟪n, y - x⟫ + t * ⟪n, v⟫ := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm, inner_add_right, real_inner_smul_right]
  rcases hW (show (t, n) ∈ I ×ˢ V from ⟨htI, hnV⟩) with hfast | hslack
  · obtain ⟨y, hy, hp⟩ := (ball_iff_support hU hc hr).mp hb n hn
    refine ⟨y, hy, ?_⟩
    rw [hshift]
    exact add_le_add hp (mul_le_mul_of_nonneg_left (le_of_lt hfast) ht.le)
  · obtain ⟨y, hy, hp⟩ := mem_iUnion₂.mp hslack
    refine ⟨y, hy, ?_⟩
    rw [hshift]
    exact le_of_lt hp

/-- If the active hull missed zero, strict separation from this compact convex
set would supply a direction and a positive margin for the improvement lemma. -/
private theorem equilibrium (hU : Domain U) (hc : Convex ℝ U)
    {x : Space d} {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ U)
    (hmax : ∀ (z : Space d) (s : ℝ), ball z s ⊆ U → s ≤ r) :
    (0 : Space d) ∈ convexHull ℝ (active U x r) := by
  by_contra hz
  obtain ⟨f, b, hbpos, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (compact_hull (compact_active U x r)).isClosed hz
  rw [map_zero] at hbpos
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
  have hv : ∀ n ∈ active U x r, b < ⟪n, v⟫ := by
    intro n hn
    rw [real_inner_comm, show ⟪v, n⟫ = f n from InnerProductSpace.toDual_symm_apply]
    exact hf n (subset_convexHull ℝ _ hn)
  obtain ⟨z, s, hrs, hs⟩ := improve hU hc hr hb v hbpos hv
  exact hrs.not_ge (hmax z s hs)

end Inball

/-- A bounded nonempty open convex domain has an inscribed ball and at most
d + 1 supporting unit normals in equilibrium. -/
theorem contacts_of_convex (hd : 2 ≤ d) {U : Set (Space d)}
    (hU : Domain U) (hc : Convex ℝ U) : Nonempty (Contacts U) := by
  obtain ⟨x, r, hr, hb, hmax⟩ := Inball.largest_ball hd hU
  obtain ⟨m, hm, n, w, hn, hw, hsum, heq⟩ :=
    Inball.small_combination (Inball.equilibrium hU hc hr hb hmax)
  refine ⟨⟨x, r, hr, hb, m, hm, n, ?_, w, hw, hsum, heq, ?_⟩⟩
  · intro i
    simpa using (hn i).1
  · intro i y hy
    exact mem_iInter₂.mp (hn i).2 y (subset_closure hy)

end Gap
