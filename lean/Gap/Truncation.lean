-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace Gap

theorem positive_test {e approx : ℕ → ℝ} {M err : ℝ}
    (hs : Summable e) (h0 : ∑' i, e i = 0)
    (s : Finset ℕ) (hp : ∀ i, i ∈ s ↔ 0 < e i)
    (hn : ∀ i ∈ s, approx i ≤ M)
    (herr : ∑ i ∈ s, |e i - approx i| ≤ err) :
    (∑' i, |e i|) / 2 ≤ M * s.card + err := by
  have hmass : (∑' i, |e i|) = 2 * ∑ i ∈ s, e i := by
    calc
      (∑' i, |e i|) = ∑' i, (|e i| + e i) := by
        rw [hs.abs.tsum_add hs, h0, add_zero]
      _ = ∑ i ∈ s, (|e i| + e i) := by
        apply tsum_eq_sum
        intro i hi
        have hle : e i ≤ 0 :=
          le_of_not_gt (fun h => hi ((hp i).2 h))
        rw [abs_of_nonpos hle]
        ring
      _ = 2 * ∑ i ∈ s, e i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_of_pos ((hp i).1 hi)]
        ring
  have hpoint : ∀ i ∈ s, e i ≤ M + |e i - approx i| := by
    intro i hi
    have hmain := hn i hi
    have habs := le_abs_self (e i - approx i)
    linarith
  have hsum : (∑ i ∈ s, e i) ≤ M * s.card + err := by
    calc
      (∑ i ∈ s, e i) ≤ ∑ i ∈ s, (M + |e i - approx i|) :=
        Finset.sum_le_sum hpoint
      _ = M * s.card + ∑ i ∈ s, |e i - approx i| := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ M * s.card + err := by
        linarith [herr]
  calc
    (∑' i, |e i|) / 2 = ∑ i ∈ s, e i := by
      rw [hmass]
      ring
    _ ≤ M * s.card + err := hsum

end Gap
