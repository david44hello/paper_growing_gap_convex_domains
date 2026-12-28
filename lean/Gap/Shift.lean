-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions
public import Gap.HeatPower
public import Gap.RankPower

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d j : ℕ} {U : Set (Space d)}

def heatConstant (d : ℕ) : ℝ := Real.exp 1 * (4 * Real.pi) ^ (-(d : ℝ) / 2)

theorem heatConstant_pos (d : ℕ) : 0 < heatConstant d := by
  unfold heatConstant
  positivity

theorem count_upper (hd : 2 ≤ d) (hU : Domain U) {k : ℝ} (hk : 0 < k) :
    (closedCount U (k^2) : ℝ) ≤ heatConstant d * vol U * k^d := by
  have ht : 0 < 1/k^2 := by positivity
  have hd' : 1 ≤ d := by omega
  have hV : volume U ≠ ⊤ := hU.bounded.measure_lt_top.ne
  exact heat_to_count hk (HeatDomain.count_le hd' hU.isOpen hV ht (k^2))
    (HeatDomain.heatTrace_le hd' hU.isOpen hV ht)

/-- The closed count retains the whole cluster at a repeated eigenvalue. -/
theorem count_mono (hd : 2 ≤ d) (hU : Domain U) : Monotone (closedCount U) := by
  intro x y hxy
  have hlim := HeatDomain.eigenvalue_atTop (by omega : 1 ≤ d) hU.isOpen hU.nonempty
    hU.bounded.measure_lt_top.ne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_gt_atTop y))
  simp only [closedCount, HeatDomain.count, ite_eq_right hU.nonempty.ne_empty]
  exact Set.ncard_le_ncard (fun i hi => le_trans hi hxy)
    ((Set.finite_Iio N).subset fun i hi =>
      show i < N from lt_of_not_ge fun h => (hN i h).not_ge hi)

theorem first_pos (hd : 2 ≤ d) (hU : Domain U) : 0 < dir U 1 := by
  by_contra! hle
  have hlim : Tendsto (fun k : ℝ => heatConstant d * vol U * k^d)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun k : ℝ => heatConstant d * vol U * k^d) := by fun_prop
    simpa [zero_pow (by omega : d ≠ 0)] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hright : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  obtain ⟨k,hk,ht⟩ := (hright.and (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  have hcount := (count_through (j := 1) hd hU).trans
    (count_mono hd hU (hle.trans (sq_nonneg k)))
  have h1 : (1 : ℝ) ≤ closedCount U (k^2) := by exact_mod_cast hcount
  exact ht.not_ge (h1.trans (count_upper hd hU hk))

theorem dir_mono (hd : 2 ≤ d) (hU : Domain U) : Monotone (dir U) :=
  fun _ _ hij => HeatDomain.eigenvalue_monotone (by omega : 1 ≤ d)
    hU.isOpen hU.nonempty (Nat.sub_le_sub_right hij 1)

def shiftConstant (d : ℕ) (c : ℝ) := c / heatConstant d ^ (1 - 1 / (d : ℝ))

theorem shiftConstant_pos (d : ℕ) {c : ℝ} (hc : 0 < c) : 0 < shiftConstant d c :=
  div_pos hc (Real.rpow_pos_of_pos (heatConstant_pos _) _)

theorem strict_shift (hd : 2 ≤ d) (hU : Domain U) {c : ℝ} (hc : 0 < c)
    (hg : ∀ k : ℝ, 0 < k → dir U 1 ≤ k^2 → GapBound U k (c * area U * k^(d-1)))
    (hj : 1 ≤ j) :
    mu U (j + ⌊shiftConstant d c * area U *
      ((j : ℝ) / vol U) ^ (1 - 1 / (d : ℝ))⌋₊) < dir U j := by
  have hl := dir_mono hd hU hj
  have hpos := (first_pos hd hU).trans_le hl
  let k := Real.sqrt (dir U j)
  have hk : 0 < k := Real.sqrt_pos.mpr hpos
  have hsq : k^2 = dir U j := Real.sq_sqrt hpos.le
  have hjc := count_through (j := j) hd hU
  have hheat := count_upper hd hU hk
  rw [hsq] at hheat
  have hj' : (j : ℝ) ≤ closedCount U (dir U j) := by exact_mod_cast hjc
  apply mu_lt_of_rank (by omega)
  intro n hn
  have hb := hg k hk (hsq.symm ▸ hl)
  unfold GapBound at hb
  rw [hsq] at hb
  exact shift_count hd (heatConstant_pos _) hc hU.volume_pos (area_nonneg U)
    hk hjc (hj'.trans hheat) (hb n hn)

end Gap
