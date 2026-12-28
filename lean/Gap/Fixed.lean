-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Convex
public import Gap.Limiting

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {U : Set (Space d)}

def dilates (U : Set (Space d)) : Set (Set (Space d)) :=
  {W | ∃ k : ℝ, 0 < k ∧ W = dilate k U}

/-- A scalar pairing tends to `m * p` with `m > 0` and `p ≥ area U / 2`.
One bound controls the product of the weight and operator norms in each test. -/
def FixedPairing (U : Set (Space d)) : Prop :=
  ∃ (B m p : ℝ) (I : ℝ → ℝ), 0 < B ∧ 0 < m ∧ area U / 2 ≤ p ∧
    Tendsto I atTop (𝓝 (m * p)) ∧
    ∀ k : ℝ, 0 < k → ∀ R : Resolution (dilate k U) (surface d),
      Nonempty (PairTest R B (I k * k^(d-1)))

/-- A bounded set is in a slab of finite positive width in any unit direction. -/
theorem bounded_slab (hd : 2 ≤ d) (hU : Domain U) :
    ∃ H : ℝ, 0 < H ∧ Slab U H := by
  obtain ⟨v,hv,_⟩ := unit_perp hd (0 : Space d)
  obtain ⟨r,hr,hsub⟩ := hU.bounded.subset_closedBall_lt 0 (0 : Space d)
  refine ⟨2*r,by positivity,v,hv,-r,?_⟩
  intro x hx
  have hx' : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall] using hsub hx
  have h := abs_real_inner_le_norm v x
  rw [hv, one_mul] at h
  exact ⟨(abs_le.mp (h.trans hx')).1, by linarith [(abs_le.mp (h.trans hx')).2]⟩

/-- For a fixed positive frequency the slab constant may depend on the set and
frequency. Strict positivity and integrality then give an absolute lower bound. -/
theorem gap_one (hd : 2 ≤ d) (hU : Domain U) (V : SlabConclusion d)
    {k : ℝ} (hk : 0 < k) : GapBound U k 1 := by
  obtain ⟨H,hH,hw⟩ := bounded_slab hd hU
  obtain ⟨c,hc,h⟩ := V (mul_pos hH hk)
  intro n hn
  have hg := h U hU k hk (by rwa [mul_div_cancel_right₀ _ hk.ne']) n hn
  have hV := hU.volume_pos
  have hlt : (closedCount U (k^2) : ℝ) < n :=
    sub_pos.mp (lt_of_lt_of_le (by positivity) hg)
  have hnat : closedCount U (k^2) < n := by exact_mod_cast hlt
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast hnat

theorem fixed_from_eventual (hd : 2 ≤ d) (hU : Domain U) (V : SlabConclusion d)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k : ℝ in atTop, GapBound U k (c * area U * k^(d-1))) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) := by
  obtain ⟨K,hK,hb⟩ := (eventually_atTop.1 (h.and (eventually_ge_atTop 1))) |>.imp
    (fun K hk => show 1 ≤ K ∧ ∀ k ≥ K, GapBound U k (c * area U * k^(d-1))
      from ⟨(hk K le_rfl).2,fun k h' => (hk k h').1⟩)
  let D := 1 + area U * K^(d-1)
  have hp := area_nonneg U
  have hD : 0 < D := by
    unfold D
    have : 0 < K := by linarith
    positivity
  refine ⟨min c (1/D),by positivity,?_⟩
  intro k hk
  by_cases hbig : K ≤ k
  · apply (hb k hbig).weaken
    gcongr
    exact min_le_left _ _
  apply (gap_one hd hU V hk).weaken
  calc
    _ ≤ (1/D) * area U * K^(d-1) := by
      gcongr
      · exact min_le_right _ _
      · exact le_of_not_ge hbig
    _ ≤ 1 := by
      rw [mul_assoc, one_div, inv_mul_le_iff₀ hD, mul_one]
      unfold D
      linarith

theorem fixed_of_pairing (hd : 2 ≤ d) (S : SpectralInput d) (T : TraceLaw d)
    (V : SlabConclusion d) (hU : Domain U) (hcut : CutoffFamily (dilates U))
    (hp : FixedPairing U) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) := by
  by_cases hz : area U = 0
  · exact ⟨1,one_pos,fun k hk => (gap_one hd hU V hk).weaken (by simp [hz])⟩
  have harea := lt_of_le_of_ne (area_nonneg U) (Ne.symm hz)
  obtain ⟨B,m,p,I,hB,hm,hp',hlim,ht⟩ := hp
  have hl : m/4 * area U < m*p := by
    nlinarith [mul_pos hm harea]
  obtain ⟨c,hc,h⟩ := index_from_test S T hcut hB (show 0 < m/4 by positivity)
  apply fixed_from_eventual hd hU V hc
  filter_upwards [eventually_gt_atTop (0:ℝ),hlim.eventually (lt_mem_nhds hl)] with k hk hI
  apply unit_to_frequency (spectralScaling d) hU hk
  rw [mul_assoc, ← area_dilate hd hk]
  apply h _ ⟨k,hk,rfl⟩ (hU.dilate hk)
  intro R
  refine ⟨_,?_,ht k hk R⟩
  rw [area_dilate hd hk, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hI.le (by positivity)

end Gap
