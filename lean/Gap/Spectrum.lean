-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace Gap

theorem trace_zero_hs {ev : ℕ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hs : Summable ev) (h0 : ∑' i, ev i = 0)
    (hb : ∀ i, |ev i| ≤ M) (s : Finset ℕ)
    (hp : ∀ i, i ∈ s ↔ 0 < ev i) :
    ∑' i, (ev i)^2 ≤ 2 * M^2 * s.card := by
  classical
  have habs : Summable (fun i => |ev i|) := hs.abs
  have hMabs : Summable (fun i => M * |ev i|) := habs.mul_left M
  have hsq_le : ∀ i, (ev i)^2 ≤ M * |ev i| := by
    intro i
    calc
      (ev i)^2 = |ev i| * |ev i| := by rw [← pow_two, sq_abs]
      _ ≤ M * |ev i| :=
        mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
  have hsq : Summable (fun i => (ev i)^2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg (ev i)) hsq_le hMabs
  have hfinite :
      (∑' i, (|ev i| + ev i)) = ∑ i ∈ s, (|ev i| + ev i) := by
    apply tsum_eq_sum
    intro i hi
    have hi_nonpos : ev i ≤ 0 := by
      apply le_of_not_gt
      intro hi_pos
      exact hi ((hp i).mpr hi_pos)
    rw [abs_of_nonpos hi_nonpos]
    ring
  have htrace : (∑' i, |ev i|) ≤ 2 * M * (s.card : ℝ) := by
    calc
      (∑' i, |ev i|) = ∑' i, (|ev i| + ev i) := by
        rw [habs.tsum_add hs, h0, add_zero]
      _ = ∑ i ∈ s, (|ev i| + ev i) := hfinite
      _ ≤ ∑ i ∈ s, (2 * M) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi_le : ev i ≤ M := (le_abs_self (ev i)).trans (hb i)
        linarith [hb i]
      _ = 2 * M * (s.card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  calc
    (∑' i, (ev i)^2) ≤ ∑' i, M * |ev i| :=
      Summable.tsum_le_tsum hsq_le hsq hMabs
    _ = M * (∑' i, |ev i|) := by rw [tsum_mul_left]
    _ ≤ M * (2 * M * (s.card : ℝ)) :=
      mul_le_mul_of_nonneg_left htrace hm
    _ = 2 * M^2 * s.card := by ring

theorem trace_zero_nonzero {ev : ℕ → ℝ} (hs : Summable ev)
    (h0 : ∑' i, ev i = 0) (hne : ∃ i, ev i ≠ 0) :
    ∃ i, 0 < ev i := by
  classical
  by_contra hpos
  have hnonpos : ∀ i, ev i ≤ 0 := by
    intro i
    apply le_of_not_gt
    intro hi
    exact hpos ⟨i, hi⟩
  obtain ⟨k, hk⟩ := hne
  let f : ℕ → ℝ := fun i => if i = k then -ev k else 0
  have hf_nonneg : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    split_ifs
    · exact neg_nonneg.mpr (hnonpos k)
    · exact le_rfl
  have hf_le : ∀ i, f i ≤ -ev i := by
    intro i
    dsimp [f]
    split_ifs with hik
    · subst i
      exact le_rfl
    · exact neg_nonneg.mpr (hnonpos i)
  have hf : Summable f :=
    Summable.of_nonneg_of_le hf_nonneg hf_le hs.neg
  have hf_sum : (∑' i, f i) = -ev k := by
    calc
      (∑' i, f i) = ∑ i ∈ ({k} : Finset ℕ), f i := by
        apply tsum_eq_sum
        intro i hi
        have hik : i ≠ k := by
          simpa only [Finset.mem_singleton] using hi
        simp [f, hik]
      _ = -ev k := by simp [f]
  have hle : -ev k ≤ 0 := by
    calc
      -ev k = ∑' i, f i := hf_sum.symm
      _ ≤ ∑' i, -ev i :=
        Summable.tsum_le_tsum hf_le hf hs.neg
      _ = 0 := by rw [tsum_neg, h0, neg_zero]
  have hk_nonneg : 0 ≤ ev k := by linarith
  exact hk (le_antisymm (hnonpos k) hk_nonneg)

end Gap
