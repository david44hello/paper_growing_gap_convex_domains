-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {U : Set (Space d)} {k H : ℝ}

theorem Domain.dilate (h : Domain U) (hk : 0 < k) : Domain (Gap.dilate k U) :=
  ⟨h.isOpen.smul₀ hk.ne', h.bounded.smul₀ k, h.nonempty.image _⟩

theorem vol_dilate (hk : 0 < k) (U : Set (Space d)) :
    vol (dilate k U) = vol U * k^d := by
  change (volume (k • U)).toReal = (volume U).toReal * _
  rw [Measure.addHaar_smul_of_nonneg volume hk.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_comm]
  simp [Space]

theorem Slab.dilate (h : Slab U (H/k)) (hk : 0 < k) : Slab (Gap.dilate k U) H := by
  obtain ⟨v, hv, a, ha⟩ := h
  refine ⟨v, hv, k*a, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [real_inner_smul_right]
  refine ⟨mul_le_mul_of_nonneg_left (ha x hx).1 hk.le, ?_⟩
  have ht := mul_le_mul_of_nonneg_left (ha x hx).2 hk.le
  rwa [mul_add, mul_div_cancel₀ _ hk.ne'] at ht

/-- The spectral scaling identities required when passing to unit frequency. -/
structure SpectralScaling (d : ℕ) : Prop where
  closed_dilate : ∀ {U : Set (Space d)} {k : ℝ}, Domain U → 0 < k →
    closedCount (dilate k U) 1 = closedCount U (k^2)
  upper_dilate : ∀ {U : Set (Space d)} {k : ℝ} {n : ℕ}, Domain U → 0 < k →
    Upper U (k^2) n → Upper (dilate k U) 1 n

theorem unit_to_frequency (h : SpectralScaling d) (hU : Domain U) (hk : 0 < k)
    {t : ℝ} (hg : GapBound (dilate k U) 1 t) : GapBound U k t := by
  intro n hn
  have ht := hg n (by simpa only [one_pow] using h.upper_dilate hU hk hn)
  rwa [one_pow, h.closed_dilate hU hk] at ht

def UnitRank (U : Set (Space d)) (n : ℕ) : Prop :=
  Upper U 1 n ∧ ∀ m, Upper U 1 m → n ≤ m

theorem unit_gap_of_exact {t : ℝ}
    (h : ∀ n, UnitRank U n → t ≤ (n : ℝ) - closedCount U 1) : GapBound U 1 t := by
  classical
  intro n hn
  rw [one_pow] at *
  have hex : ∃ m, Upper U 1 m := ⟨n, hn⟩
  have hle : (Nat.find hex : ℝ) ≤ n := by exact_mod_cast Nat.find_min' hex hn
  exact (h (Nat.find hex) ⟨Nat.find_spec hex, fun _ h' => Nat.find_min' hex h'⟩).trans
    (sub_le_sub_right hle _)

theorem unit_low_of_count (hd : 2 ≤ d) (hU : Domain U) (hk : 0 < k)
    (h : SpectralScaling d) (hl : dir U 1 ≤ k^2) : dir (dilate k U) 1 ≤ 1 := by
  by_contra! hgt
  have hd' : 1 ≤ d := by omega
  have hV := hU.dilate hk
  have hzero : closedCount (dilate k U) 1 = 0 := by
    rw [closedCount, HeatDomain.count, ite_eq_right hV.nonempty.ne_empty]
    have hmono := HeatDomain.eigenvalue_monotone hd' hV.isOpen hV.nonempty
    have hempty : {i | HeatDomain.eigenvalue (dilate k U) i ≤ 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi =>
        hgt.not_ge ((hmono (Nat.zero_le i)).trans hi)
    rw [hempty, Set.ncard_empty]
  rw [h.closed_dilate hU hk] at hzero
  have hlim := HeatDomain.eigenvalue_atTop hd' hU.isOpen hU.nonempty hU.bounded.measure_lt_top.ne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_gt_atTop (k^2)))
  have hfin : {i | HeatDomain.eigenvalue U i ≤ k^2}.Finite :=
    (Set.finite_Iio N).subset fun i hi =>
      show i < N from lt_of_not_ge fun he => (hN i he).not_ge hi
  rw [closedCount, HeatDomain.count, ite_eq_right hU.nonempty.ne_empty] at hzero
  exact (Set.ncard_pos hfin |>.mpr ⟨0, hl⟩).ne' hzero

end Gap
