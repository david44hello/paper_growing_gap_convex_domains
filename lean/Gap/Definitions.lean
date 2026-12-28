-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import HeatDomain.FiniteVolume

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap


variable {d : ℕ} {U : Set (Space d)}

theorem Domain.volume_pos (h : Domain U) : 0 < vol U :=
  ENNReal.toReal_pos (h.isOpen.measure_pos volume h.nonempty).ne'
    h.bounded.measure_lt_top.ne

theorem area_nonneg (U : Set (Space d)) : 0 ≤ area U := ENNReal.toReal_nonneg

def dilate (r : ℝ) (U : Set (Space d)) := (fun x => r • x) '' U

theorem mu_lt_of_rank {j : ℕ} {E : ℝ} (hj : 1 ≤ j)
    (h : ∀ n, Upper U E n → j ≤ n) : mu U j < E := by
  have hnot : ¬ Upper U E (j-1) := fun hu => by have := h _ hu; omega
  unfold Upper at hnot
  push Not at hnot
  obtain ⟨m, e, hnon, he, ht, hm⟩ := hnot
  refine lt_of_le_of_lt (csInf_le ?_ ?_) he
  · exact ⟨0, fun _ hx => hx.1⟩
  · exact ⟨hnon, m, by omega, ht⟩

theorem GapBound.weaken {k t s : ℝ} (h : GapBound U k t) (hst : s ≤ t) :
    GapBound U k s := fun n hn => hst.trans (h n hn)

theorem count_through {j : ℕ} (hd : 2 ≤ d) (hU : Domain U) :
    j ≤ closedCount U (dir U j) := by
  have hdim : 1 ≤ d := by omega
  have hlim := HeatDomain.eigenvalue_atTop hdim hU.isOpen hU.nonempty
    hU.bounded.measure_lt_top.ne
  have hmono := HeatDomain.eigenvalue_monotone hdim hU.isOpen hU.nonempty
  rw [closedCount, HeatDomain.count, ite_eq_right hU.nonempty.ne_empty]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_gt_atTop (dir U j)))
  have hfin : {i | HeatDomain.eigenvalue U i ≤ dir U j}.Finite :=
    (Set.finite_Iio N).subset fun i hi =>
      show i < N from lt_of_not_ge fun h => (hN i h).not_ge hi
  calc
    j = (Set.Iio j).ncard := by simp
    _ ≤ _ := Set.ncard_le_ncard (fun i hi =>
      hmono (show i ≤ j - 1 from by change i < j at hi; omega)) hfin

end Gap
