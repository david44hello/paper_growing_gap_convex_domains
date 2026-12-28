-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import Gap.Analysis

/-!
# Short chords of convex sets

Work in coordinates on the projection plane, of dimension m = d - 1.
The input `ConcaveOn ℝ D ℓ` includes convexity of D. Positivity is used
for a strict inequality on the contracted domain, so that chords of length
exactly t are counted among the short ones.

* `shortChords_volume_le` starts with a bounded open D, the positive concave
  length function and a point where its value is at least 2 R.
* `chordLength_volume_le` derives those data from a bounded open convex U
  containing an open ball of radius R in orthogonal coordinates.
* `chordMismatch_integral_le` also uses surface and normal data and a
  projection identity. `chordProjection_of_areaFormula` obtains that identity
  from the area formula with multiplicity for the given surface measure.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Gap

variable {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
  {ℓ : EuclideanSpace ℝ (Fin m) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)} {R t : ℝ}

/-- Concavity on the open projection suffices for measurability at every threshold. -/
theorem shortChords_measurableSet (ho : IsOpen D) (hc : ConcaveOn ℝ D ℓ) (t : ℝ) :
    MeasurableSet {y ∈ D | ℓ y ≤ t} := by
  have hopen := (hc.continuousOn ho).isOpen_inter_preimage ho (isOpen_Ioi (a := t))
  have heq : {y ∈ D | ℓ y ≤ t} = D \ (D ∩ ℓ ⁻¹' Ioi t) := by
    ext y
    simp only [mem_ofPred_eq, mem_sdiff, mem_inter_iff, mem_preimage, mem_Ioi, not_and,
      not_lt]
    tauto
  rw [heq]
  exact ho.measurableSet.diff hopen.measurableSet

/-- The contraction about the projected incenter lies in the strict superlevel set. -/
theorem shortChords_homothety_subset (hc : ConcaveOn ℝ D ℓ) (hpos : ∀ y ∈ D, 0 < ℓ y)
    (hy₀ : y₀ ∈ D) (hR : 0 < R) (hpeak : 2 * R ≤ ℓ y₀) (ht : 0 < t) (hlt : t < 2 * R) :
    AffineMap.homothety y₀ (1 - t / (2 * R)) '' D ⊆ {y ∈ D | t < ℓ y} := by
  have hden : 0 < 2 * R := by positivity
  have ha := div_pos ht hden
  have hb := sub_pos.mpr ((div_lt_one hden).mpr hlt)
  have hab : t / (2 * R) + (1 - t / (2 * R)) = 1 := by ring
  rintro _ ⟨y, hy, rfl⟩
  rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module, sub_sub_cancel]
  refine ⟨hc.1 hy₀ hy ha.le hb.le hab, ?_⟩
  apply lt_of_lt_of_le _ (hc.2 hy₀ hy ha.le hb.le hab)
  simp only [smul_eq_mul]
  calc
    t = t / (2 * R) * (2 * R) := (div_mul_cancel₀ t hden.ne').symm
    _ ≤ t / (2 * R) * ℓ y₀ := mul_le_mul_of_nonneg_left hpeak ha.le
    _ < _ := lt_add_of_pos_right _ (mul_pos hb (hpos y hy))

/-- The short-chord set has volume at most that of the part of D outside
its homothetic copy. This retains the full power before applying Bernoulli. -/
theorem shortChords_volume_le_pow (hb : Bornology.IsBounded D) (ho : IsOpen D)
    (hc : ConcaveOn ℝ D ℓ) (hpos : ∀ y ∈ D, 0 < ℓ y) (hy₀ : y₀ ∈ D)
    (hR : 0 < R) (hpeak : 2 * R ≤ ℓ y₀) (ht : 0 < t) (hlt : t < 2 * R) :
    volume.real {y ∈ D | ℓ y ≤ t} ≤ (1 - (1 - t / (2 * R)) ^ m) * volume.real D := by
  let r := 1 - t / (2 * R)
  have hr : 0 < r := sub_pos.mpr ((div_lt_one (by positivity : 0 < 2 * R)).mpr hlt)
  let A := AffineMap.homothety y₀ r '' D
  have hlong : A ⊆ {y ∈ D | t < ℓ y} :=
    shortChords_homothety_subset hc hpos hy₀ hR hpeak ht hlt
  have hsub : A ⊆ D := fun _ hy => (hlong hy).1
  have hmeas : MeasurableSet A := (AffineMap.homothety_isOpenMap y₀ r hr.ne' D ho).measurableSet
  have hscale : volume.real A = r ^ m * volume.real D := by
    unfold A
    rw [measureReal_def, Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hr.le _)]
    rfl
  have hfin : volume D ≠ ∞ := hb.measure_lt_top.ne
  calc
    volume.real {y ∈ D | ℓ y ≤ t} ≤ volume.real (D \ A) :=
      measureReal_mono (fun _ hy => ⟨hy.1, fun ha => (hlong ha).2.not_ge hy.2⟩)
        (measure_ne_top_of_subset sdiff_subset hfin)
    _ = volume.real D - r ^ m * volume.real D := by
      rw [measureReal_sdiff hsub hmeas hfin, hscale]
    _ = _ := by rw [sub_mul, one_mul]

/-- Section 4. For all positive t the fraction of short chords is at most m t / (2 R).
The dimension lower bound is needed only when t is at least the inball diameter. -/
theorem shortChords_volume_le (hm : 1 ≤ m) (hb : Bornology.IsBounded D) (ho : IsOpen D)
    (hc : ConcaveOn ℝ D ℓ) (hpos : ∀ y ∈ D, 0 < ℓ y) (hy₀ : y₀ ∈ D)
    (hR : 0 < R) (hpeak : 2 * R ≤ ℓ y₀) (ht : 0 < t) :
    volume.real {y ∈ D | ℓ y ≤ t} ≤ (m : ℝ) * volume.real D * t / (2 * R) := by
  have hden : 0 < 2 * R := by positivity
  have hvol : 0 ≤ volume.real D := measureReal_nonneg
  by_cases hlt : t < 2 * R
  · have hu := (div_lt_one hden).mpr hlt
    have hbern : 1 - (1 - t / (2 * R)) ^ m ≤ (m : ℝ) * (t / (2 * R)) := by
      linarith only [one_add_mul_sub_le_pow (by linarith : -1 ≤ 1 - t / (2 * R)) m]
    refine (shortChords_volume_le_pow hb ho hc hpos hy₀ hR hpeak ht hlt).trans ?_
    exact (mul_le_mul_of_nonneg_right hbern hvol).trans_eq (by ring)
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hratio : 1 ≤ t / (2 * R) := (one_le_div hden).mpr (le_of_not_gt hlt)
    calc
      volume.real {y ∈ D | ℓ y ≤ t} ≤ volume.real D :=
        measureReal_mono (fun _ hy => hy.1) hb.measure_lt_top.ne
      _ ≤ ((m : ℝ) * (t / (2 * R))) * volume.real D :=
        le_mul_of_one_le_left hvol (one_le_mul_of_one_le_of_one_le hm' hratio)
      _ = _ := by ring

/-- The sole extra input here is an upper bound P on the projected volume. -/
theorem shortChords_volume_le_of_projection (hm : 1 ≤ m) (hb : Bornology.IsBounded D)
    (ho : IsOpen D) (hc : ConcaveOn ℝ D ℓ) (hpos : ∀ y ∈ D, 0 < ℓ y) (hy₀ : y₀ ∈ D)
    (hR : 0 < R) (hpeak : 2 * R ≤ ℓ y₀) (ht : 0 < t) {P : ℝ} (hproj : volume.real D ≤ P) :
    volume.real {y ∈ D | ℓ y ≤ t} ≤ (m : ℝ) * P * t / (2 * R) := by
  refine (shortChords_volume_le hm hb ho hc hpos hy₀ hR hpeak ht).trans ?_
  gcongr

/-! ## Obtaining the inputs from vertical fibers

Write points in orthogonal coordinates (y,s) with the chord direction last.
We only use the product topology and vector space structure. The inball
condition uses the Euclidean sum of squares explicitly.
-/

section Vertical

variable {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
  {y : EuclideanSpace ℝ (Fin m)} {s₀ : ℝ}

/-- The set of heights above y inside U. -/
def chordFiber (U : Set (EuclideanSpace ℝ (Fin m) × ℝ)) (y : EuclideanSpace ℝ (Fin m)) :
    Set ℝ := {s | (y, s) ∈ U}

/-- Length is evaluated only on the projection, where the fiber is nonempty. -/
noncomputable def chordLength (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup (chordFiber U y) - sInf (chordFiber U y)

private theorem fiber_nonempty (hy : y ∈ Prod.fst '' U) : (chordFiber U y).Nonempty := by
  obtain ⟨⟨_, s⟩, hs, rfl⟩ := hy
  exact ⟨s, hs⟩

private theorem fiber_bounded (hb : Bornology.IsBounded U) (y : EuclideanSpace ℝ (Fin m)) :
    Bornology.IsBounded (chordFiber U y) :=
  hb.image_snd.subset fun s hs => ⟨(y, s), hs, rfl⟩

private theorem fiber_open (ho : IsOpen U) (y : EuclideanSpace ℝ (Fin m)) :
    IsOpen (chordFiber U y) :=
  ho.preimage (show Continuous (fun s : ℝ => (y, s)) by fun_prop)

private theorem fiber_convex (hc : Convex ℝ U) (y : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (chordFiber U y) := by
  intro s hs t ht a b ha hb hab
  have h := hc (show (y, s) ∈ U from hs) (show (y, t) ∈ U from ht) ha hb hab
  change (a • y + b • y, a • s + b • t) ∈ U at h
  rwa [← add_smul, hab, one_smul] at h

private theorem fiber_closure_bounds (hb : Bornology.IsBounded U)
    (y : EuclideanSpace ℝ (Fin m)) :
    closure (chordFiber U y) ⊆ Icc (sInf (chordFiber U y)) (sSup (chordFiber U y)) :=
  closure_minimal (subset_Icc_csInf_csSup (fiber_bounded hb y).bddBelow
    (fiber_bounded hb y).bddAbove) isClosed_Icc

/-- Every nonempty fiber contains two distinct heights by openness. -/
theorem chordLength_pos (hb : Bornology.IsBounded U) (ho : IsOpen U)
    (hy : y ∈ Prod.fst '' U) : 0 < chordLength U y := by
  obtain ⟨s, hs⟩ := fiber_nonempty hy
  obtain ⟨t, hst, ht⟩ := Filter.Eventually.exists_gt ((fiber_open ho y).mem_nhds hs)
  exact sub_pos.mpr ((csInf_le (fiber_bounded hb y).bddBelow hs).trans_lt
    (hst.trans_le (le_csSup (fiber_bounded hb y).bddAbove ht)))

/-- Convex combinations of heights in two fibers lie in the interpolated fiber.
Passing to closures also allows both extremal heights, even when U is open. -/
theorem chordLength_concaveOn (hb : Bornology.IsBounded U) (hc : Convex ℝ U) :
    ConcaveOn ℝ (Prod.fst '' U) (chordLength U) := by
  refine ⟨hc.linear_image (LinearMap.fst ℝ _ _), ?_⟩
  intro x hx y hy a b ha hb' hab
  have hm : MapsTo (fun p : ℝ × ℝ => a • p.1 + b • p.2)
      (chordFiber U x ×ˢ chordFiber U y) (chordFiber U (a • x + b • y)) := by
    intro p hp
    exact hc (show (x, p.1) ∈ U from hp.1) (show (y, p.2) ∈ U from hp.2) ha hb' hab
  have hm' := hm.closure (by fun_prop)
  rw [closure_prod_eq] at hm'
  have hmax := (fiber_closure_bounds hb _ (hm' (mk_mem_prod
    (csSup_mem_closure (fiber_nonempty hx) (fiber_bounded hb x).bddAbove)
    (csSup_mem_closure (fiber_nonempty hy) (fiber_bounded hb y).bddAbove)))).2
  have hmin := (fiber_closure_bounds hb _ (hm' (mk_mem_prod
    (csInf_mem_closure (fiber_nonempty hx) (fiber_bounded hb x).bddBelow)
    (csInf_mem_closure (fiber_nonempty hy) (fiber_bounded hb y).bddBelow)))).1
  unfold chordLength
  rw [smul_sub, smul_sub, sub_add_sub_comm]
  exact sub_le_sub hmax hmin

/-- The open inball supplies a diameter in the central fiber. No boundary point
of the ball is required to be in U. -/
theorem chordLength_of_inball (hb : Bornology.IsBounded U) (hR : 0 < R)
    (hball : ∀ y s, dist y y₀ ^ 2 + (s - s₀) ^ 2 < R ^ 2 → (y, s) ∈ U) :
    y₀ ∈ Prod.fst '' U ∧ 2 * R ≤ chordLength U y₀ := by
  have hdiam : Ioo (s₀ - R) (s₀ + R) ⊆ chordFiber U y₀ := by
    intro s hs
    apply hball
    rw [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    nlinarith only [mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)]
  have hlt : s₀ - R < s₀ + R := by linarith
  refine ⟨⟨(y₀, s₀), hdiam ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  have hseg := (closure_mono hdiam).trans (fiber_closure_bounds hb y₀)
  rw [closure_Ioo hlt.ne] at hseg
  unfold chordLength
  linarith only [(hseg (left_mem_Icc.mpr hlt.le)).1, (hseg (right_mem_Icc.mpr hlt.le)).2]

/-- Short-chord bound with only the geometric domain and inball as inputs. -/
theorem chordLength_volume_le (hm : 1 ≤ m) (hb : Bornology.IsBounded U) (ho : IsOpen U)
    (hc : Convex ℝ U) (hR : 0 < R)
    (hball : ∀ y s, dist y y₀ ^ 2 + (s - s₀) ^ 2 < R ^ 2 → (y, s) ∈ U) (ht : 0 < t) :
    volume.real {y ∈ Prod.fst '' U | chordLength U y ≤ t} ≤
      (m : ℝ) * volume.real (Prod.fst '' U) * t / (2 * R) := by
  obtain ⟨hy₀, hpeak⟩ := chordLength_of_inball hb hR hball
  exact shortChords_volume_le hm hb.image_fst (isOpenMap_fst _ ho)
    (chordLength_concaveOn hb hc) (fun _ => chordLength_pos hb ho) hy₀ hR hpeak ht

/-- Above an interior projection point the vertical slice of the closure adds
precisely the limiting heights. The open segment from an interior point to
the wall stays inside U. -/
theorem chordFiber_closure (ho : IsOpen U) (hc : Convex ℝ U) (hy : y ∈ Prod.fst '' U) :
    chordFiber (closure U) y = closure (chordFiber U y) := by
  refine Subset.antisymm ?_
    ((show Continuous (fun s : ℝ => (y, s)) by fun_prop).closure_preimage_subset U)
  intro s hs
  obtain ⟨r, hr⟩ := fiber_nonempty hy
  have hr' : (y, r) ∈ interior U := by
    rw [ho.interior_eq]
    exact hr
  have hseg : openSegment ℝ r s ⊆ chordFiber U y := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have h := interior_subset (hc.combo_interior_closure_mem_interior hr'
      (show (y, s) ∈ closure U from hs) ha hb.le hab)
    change (a • y + b • y, a • r + b • s) ∈ U at h
    rwa [← add_smul, hab, one_smul] at h
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ..))

/-- The vertical support inequality determines the upper endpoint. In particular
two such wall points over the same interior projection point coincide. -/
theorem chord_upper_endpoint (hb : Bornology.IsBounded U) (ho : IsOpen U) (hc : Convex ℝ U)
    (hy : y ∈ Prod.fst '' U) {s : ℝ} (hw : (y, s) ∈ closure U)
    (hs : ∀ r, (y, r) ∈ U → r ≤ s) : sSup (chordFiber U y) = s := by
  have hmem : s ∈ closure (chordFiber U y) := by
    rw [← chordFiber_closure ho hc hy]
    exact hw
  exact le_antisymm (csSup_le (fiber_nonempty hy) hs) (fiber_closure_bounds hb y hmem).2

/-- At an upper endpoint the inward translate misses U exactly for a short
chord. Equality of the length with t counts as a miss because U is open. -/
theorem chordMismatch_iff (hb : Bornology.IsBounded U) (ho : IsOpen U) (hc : Convex ℝ U)
    (hy : y ∈ Prod.fst '' U) {s : ℝ} (hw : (y, s) ∈ closure U)
    (hs : ∀ r, (y, r) ∈ U → r ≤ s) (ht : 0 < t) :
    (y, s - t) ∉ U ↔ chordLength U y ≤ t := by
  have htop := chord_upper_endpoint hb ho hc hy hw hs
  unfold chordLength
  rw [htop]
  constructor
  · intro hmiss
    by_contra! hlt
    have hinf := csInf_mem_closure (fiber_nonempty hy) (fiber_bounded hb y).bddBelow
    have hsup := csSup_mem_closure (fiber_nonempty hy) (fiber_bounded hb y).bddAbove
    rw [htop] at hsup
    apply hmiss
    exact (fiber_convex hc y).Ioo_subset_of_mem_closure hinf hsup
      (show s - t ∈ Ioo _ _ from ⟨by linarith, sub_lt_self _ ht⟩)
  · intro hshort hin
    have hin' : s - t ∈ chordFiber U y := hin
    obtain ⟨r, hr, hr'⟩ := Filter.Eventually.exists_lt ((fiber_open ho y).mem_nhds hin')
    linarith only [hshort, hr, csInf_le (fiber_bounded hb y).bddBelow hr']

/-! ## Conversion by the projection formula

Here σ denotes wall area and j the signed vertical component of the normal.
The input harea is the projection formula as a measure identity, independent
of t. The weight ofReal j keeps just the upward-facing part. The hypotheses
hwall and hsupport place σ almost everywhere in the closure of U and give
the supporting plane inequality along each vertical fiber. The bound hj₁
comes from the unit length of the normal.
-/

variable {σ : Measure (EuclideanSpace ℝ (Fin m) × ℝ)}
  {j : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}

/- On fibers over D take the upper wall. On empty fibers keep the points
with nonnegative j. This convention makes the weight identity valid there
as well, while the projected side wall will have zero volume. -/
private def upperPatch (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (j : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) :=
  {x | (∀ r, (x.1, r) ∈ U → r ≤ x.2) ∧ (x.1 ∈ Prod.fst '' U ∨ 0 ≤ j x)}

private theorem upperPatch_measurable (ho : IsOpen U) (hj : Measurable j) :
    MeasurableSet (upperPatch U j) := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin m) × ℝ | ∀ r, (x.1, r) ∈ U → r ≤ x.2} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun r => isClosed_imp ?_ (isClosed_le continuous_const continuous_snd)
    exact ho.preimage (show Continuous (fun x : EuclideanSpace ℝ (Fin m) × ℝ => (x.1, r))
      by fun_prop)
  exact hclosed.measurableSet.inter
    (((isOpenMap_fst _ ho).measurableSet.preimage measurable_fst).union
      (measurableSet_le measurable_const hj))

private theorem upperPatch_weight (ho : IsOpen U) {x : EuclideanSpace ℝ (Fin m) × ℝ}
    (hs : ∀ r, (x.1, r) ∈ U → j x * (r - x.2) ≤ 0) :
    (upperPatch U j).indicator (fun z => ENNReal.ofReal |j z|) x = ENNReal.ofReal (j x) := by
  by_cases hx : x ∈ upperPatch U j
  · have hnonneg : 0 ≤ j x := by
      rcases hx.2 with hπ | hj
      · obtain ⟨r, hr⟩ := fiber_nonempty hπ
        obtain ⟨s, hsr, hs'⟩ := Filter.Eventually.exists_lt ((fiber_open ho x.1).mem_nhds hr)
        have hlt := hsr.trans_le (hx.1 r hr)
        exact le_of_not_gt fun h =>
          (mul_pos_of_neg_of_neg h (sub_neg.mpr hlt)).not_ge (hs s hs')
      · exact hj
    rw [indicator_of_mem hx, abs_of_nonneg hnonneg]
  · rw [indicator_of_notMem hx, eq_comm, ENNReal.ofReal_eq_zero]
    by_contra! hpos
    exact hx ⟨fun r hr => le_of_not_gt fun h =>
      (mul_pos hpos (sub_pos.mpr h)).not_ge (hs r hr), Or.inr hpos.le⟩

private theorem upperPatch_fiber (hb : Bornology.IsBounded U) (ho : IsOpen U) (hc : Convex ℝ U)
    (hy : y ∈ Prod.fst '' U) (hD : y ∈ D) (j : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) :
    chordFiber ((upperPatch U j ∩ Prod.fst ⁻¹' D) ∩ frontier U) y =
      {sSup (chordFiber U y)} := by
  ext s
  constructor
  · intro hs
    exact (chord_upper_endpoint hb ho hc hy (frontier_subset_closure hs.2) hs.1.1.1).symm
  · intro hs
    obtain rfl := mem_singleton_iff.mp hs
    have htop := (isLUB_csSup (fiber_nonempty hy) (fiber_bounded hb y).bddAbove).1
    refine ⟨⟨⟨fun _ hr => htop hr, Or.inl hy⟩, hD⟩, ?_⟩
    rw [ho.frontier_eq]
    constructor
    · have h := csSup_mem_closure (fiber_nonempty hy) (fiber_bounded hb y).bddAbove
      rw [← chordFiber_closure ho hc hy] at h
      exact h
    · intro hin
      have hin' : sSup (chordFiber U y) ∈ chordFiber U y := hin
      obtain ⟨r, hr, hr'⟩ := Filter.Eventually.exists_gt ((fiber_open ho y).mem_nhds hin')
      exact hr.not_ge (htop hr')

/-- Derive the one-sided projection identity from the area formula with
multiplicity for Borel patches S. The input hformula integrates the absolute
Jacobian on S and counts all heights in the patch on the wall.
Convexity makes the upper multiplicity one on the projection and the
exceptional frontier null. -/
theorem chordProjection_of_areaFormula (hb : Bornology.IsBounded U) (ho : IsOpen U)
    (hc : Convex ℝ U) (hj : Measurable j)
    (hsupport : ∀ᵐ x ∂σ, ∀ r, (x.1, r) ∈ U → j x * (r - x.2) ≤ 0)
    (hformula : ∀ S, MeasurableSet S →
      (∫⁻ x in S, ENNReal.ofReal |j x| ∂σ) =
        ∫⁻ y, (chordFiber (S ∩ frontier U) y).encard.toENNReal) :
    (σ.withDensity (fun x => ENNReal.ofReal (j x))).map Prod.fst =
      volume.restrict (Prod.fst '' U) := by
  have hD : Convex ℝ (Prod.fst '' U) := hc.linear_image (LinearMap.fst ℝ _ _)
  have hnull := measure_eq_zero_iff_ae_notMem.mp (hD.addHaar_frontier volume)
  have hW := upperPatch_measurable ho hj
  ext B hB
  have hpre : MeasurableSet (Prod.fst ⁻¹' B : Set (EuclideanSpace ℝ (Fin m) × ℝ)) :=
    hB.preimage measurable_fst
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ hpre,
    Measure.restrict_apply hB, ← lintegral_indicator_one
      (hB.inter (isOpenMap_fst _ ho).measurableSet)]
  calc
    _ = ∫⁻ x in Prod.fst ⁻¹' B,
        (upperPatch U j).indicator (fun z => ENNReal.ofReal |j z|) x ∂σ :=
      lintegral_congr_ae ((ae_restrict_of_ae hsupport).mono fun _ hx =>
        (upperPatch_weight ho hx).symm)
    _ = ∫⁻ y, (chordFiber ((upperPatch U j ∩ Prod.fst ⁻¹' B) ∩ frontier U) y).encard.toENNReal := by
      rw [lintegral_indicator hW, Measure.restrict_restrict hW, hformula _ (hW.inter hpre)]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hnull] with y hy
      by_cases h : y ∈ B ∩ (Prod.fst '' U)
      · rw [upperPatch_fiber hb ho hc h.2 h.1 j, encard_singleton, ENat.toENNReal_one,
          indicator_of_mem h, Pi.one_apply]
      · have hemp : chordFiber ((upperPatch U j ∩ Prod.fst ⁻¹' B) ∩ frontier U) y = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          have hcl : y ∈ closure (Prod.fst '' U) :=
            closure_subset_preimage_closure_image continuous_fst
              (show (y, s) ∈ closure U from frontier_subset_closure hs.2)
          exact hy ⟨hcl, fun hi => h ⟨hs.1.2, interior_subset hi⟩⟩
        rw [hemp, encard_empty, ENat.toENNReal_zero, indicator_of_notMem h]

/-- Total mass in the projection formula gives the perimeter comparison. -/
theorem chordProjection_volume_le [IsFiniteMeasure σ] (hj₁ : ∀ᵐ x ∂σ, j x ≤ 1)
    (harea : (σ.withDensity (fun x => ENNReal.ofReal (j x))).map Prod.fst =
      volume.restrict (Prod.fst '' U)) :
    volume.real (Prod.fst '' U) ≤ σ.real univ := by
  have hle : σ.withDensity (fun x => ENNReal.ofReal (j x)) ≤ σ := by
    refine (withDensity_mono (g := 1) ?_).trans (le_of_eq withDensity_one)
    exact hj₁.mono fun x hx => ENNReal.ofReal_le_one.mpr hx
  rw [← measureReal_restrict_apply_univ (μ := volume) (Prod.fst '' U), ← harea,
    map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact ENNReal.toReal_mono (measure_ne_top σ univ) (hle univ)

/-- The projection identity converts the weighted mismatch integral to the
volume of the short-chord set, including at atoms of the length distribution. -/
theorem chordMismatch_integral_eq (hb : Bornology.IsBounded U) (ho : IsOpen U)
    (hc : Convex ℝ U) (ht : 0 < t) (hj : Measurable j)
    (hwall : ∀ᵐ x ∂σ, x ∈ closure U)
    (hsupport : ∀ᵐ x ∂σ, ∀ r, (x.1, r) ∈ U → j x * (r - x.2) ≤ 0)
    (harea : (σ.withDensity (fun x => ENNReal.ofReal (j x))).map Prod.fst =
      volume.restrict (Prod.fst '' U)) :
    (∫ x in {x | 0 < j x ∧ (x.1, x.2 - t) ∉ U}, j x ∂σ) =
      volume.real {y ∈ Prod.fst '' U | chordLength U y ≤ t} := by
  let ν := σ.withDensity (fun x => ENNReal.ofReal (j x))
  let A := {y ∈ Prod.fst '' U | chordLength U y ≤ t}
  let M := {x | 0 < j x ∧ (x.1, x.2 - t) ∉ U}
  have hA : MeasurableSet A :=
    shortChords_measurableSet (isOpenMap_fst _ ho) (chordLength_concaveOn hb hc) t
  have hM : MeasurableSet M := by
    have hshift : Continuous (fun x : EuclideanSpace ℝ (Fin m) × ℝ => (x.1, x.2 - t)) :=
      by fun_prop
    exact (measurableSet_lt measurable_const hj).inter (ho.preimage hshift).measurableSet.compl
  have hproj : ∀ᵐ x ∂ν, x.1 ∈ Prod.fst '' U := by
    apply ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable
    rw [show ν.map Prod.fst = _ from harea]
    exact ae_restrict_mem (isOpenMap_fst _ ho).measurableSet
  have hmatch : M =ᵐ[ν] Prod.fst ⁻¹' A := by
    rw [Filter.eventuallyEqSet_iff]
    apply (ae_withDensity_iff hj.ennreal_ofReal).mpr
    filter_upwards [hwall, hsupport, (ae_withDensity_iff hj.ennreal_ofReal).mp hproj]
      with x hx hs hπ hjx
    have hpos := ENNReal.ofReal_ne_zero_iff.mp hjx
    have htop : ∀ r, (x.1, r) ∈ U → r ≤ x.2 := by
      intro r hr
      exact le_of_not_gt fun h => (mul_pos hpos (sub_pos.mpr h)).not_ge (hs r hr)
    change (0 < j x ∧ (x.1, x.2 - t) ∉ U) ↔ (x.1 ∈ Prod.fst '' U ∧ chordLength U x.1 ≤ t)
    rw [and_iff_right hpos, and_iff_right (hπ hjx)]
    exact chordMismatch_iff hb ho hc (hπ hjx) hx htop ht
  have hnonneg : 0 ≤ᵐ[σ.restrict M] j :=
    (ae_restrict_mem hM).mono fun _ hx => hx.1.le
  calc
    (∫ x in M, j x ∂σ) = ν.real M := by
      rw [integral_eq_lintegral_of_nonneg_ae hnonneg hj.aestronglyMeasurable]
      exact (withDensity_real_apply _ hM).symm
    _ = ν.real (Prod.fst ⁻¹' A) := measureReal_congr hmatch
    _ = (ν.map Prod.fst).real A := (map_measureReal_apply measurable_fst hA).symm
    _ = volume.real A := by
      rw [show ν.map Prod.fst = _ from harea, measureReal_restrict_apply hA,
        inter_eq_self_of_subset_left (show A ⊆ Prod.fst '' U from fun _ hy => hy.1)]

/-- Section 4 in vertical coordinates. The projection formula and the bound
on the normal component give the constant m/2 multiplying P t / R, where
P is the total surface measure. -/
theorem chordMismatch_integral_le [IsFiniteMeasure σ]
    (hm : 1 ≤ m) (hb : Bornology.IsBounded U) (ho : IsOpen U) (hc : Convex ℝ U)
    (hR : 0 < R) (hball : ∀ y s, dist y y₀ ^ 2 + (s - s₀) ^ 2 < R ^ 2 → (y, s) ∈ U)
    (ht : 0 < t) (hj : Measurable j) (hj₁ : ∀ᵐ x ∂σ, j x ≤ 1)
    (hwall : ∀ᵐ x ∂σ, x ∈ closure U)
    (hsupport : ∀ᵐ x ∂σ, ∀ r, (x.1, r) ∈ U → j x * (r - x.2) ≤ 0)
    (harea : (σ.withDensity (fun x => ENNReal.ofReal (j x))).map Prod.fst =
      volume.restrict (Prod.fst '' U)) :
    (∫ x in {x | 0 < j x ∧ (x.1, x.2 - t) ∉ U}, j x ∂σ) ≤
      (m : ℝ) * σ.real univ * t / (2 * R) := by
  rw [chordMismatch_integral_eq hb ho hc ht hj hwall hsupport harea]
  refine (chordLength_volume_le hm hb ho hc hR hball ht).trans ?_
  have hproj := chordProjection_volume_le hj₁ harea
  gcongr

end Vertical

end Gap
