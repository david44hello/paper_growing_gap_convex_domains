-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

theorem heatDensity_le_of_diagonal
    {lam : ℕ → ℝ} {v : ℕ → ℂ} {s : Finset ℕ} {K : ℝ}
    (hcut : ∀ i ∈ s, lam i ≤ 1)
    (hsum : Summable (fun i => Real.exp (-lam i) * ‖v i‖ ^ 2))
    (hdiag : (∑' i, Real.exp (-lam i) * ‖v i‖ ^ 2) = K) :
    (∑ i ∈ s, ‖v i‖ ^ 2) ≤ Real.exp 1 * K := by
  calc
    (∑ i ∈ s, ‖v i‖ ^ 2)
        ≤ ∑ i ∈ s, Real.exp 1 * (Real.exp (-lam i) * ‖v i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
      apply le_mul_of_one_le_left (sq_nonneg _)
      exact Real.exp_zero.symm.le.trans
        (Real.exp_le_exp.mpr (sub_nonneg.mpr (hcut i hi)))
    _ = Real.exp 1 * (∑ i ∈ s, Real.exp (-lam i) * ‖v i‖ ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * K := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← hdiag]
      exact hsum.sum_le_tsum s fun i _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} {lam : ℕ → ℝ} {u : ℕ → X → ℂ} {heatKernel : X → ℝ}

theorem heatDensity_le_ae
    {s : Finset ℕ}
    (_hnonneg : ∀ i, 0 ≤ lam i)
    (hcut : ∀ i ∈ s, lam i ≤ 1)
    (hsum : ∀ᵐ x ∂μ,
      Summable (fun i => Real.exp (-lam i) * ‖u i x‖ ^ 2))
    (hdiag : ∀ᵐ x ∂μ,
      (∑' i, Real.exp (-lam i) * ‖u i x‖ ^ 2) = heatKernel x)
    (hheat : ∀ᵐ x ∂μ,
      heatKernel x ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2)) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, ‖u i x‖ ^ 2) ≤
      Real.exp 1 * (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
  filter_upwards [hsum, hdiag, hheat] with x hsumx hdiagx hheatx
  exact (heatDensity_le_of_diagonal
    (v := fun i => u i x) hcut hsumx hdiagx).trans
      (mul_le_mul_of_nonneg_left hheatx (Real.exp_pos _).le)

theorem heatDensity_fin_le_ae
    {n : ℕ}
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hcut : ∀ i : Fin n, lam i.val ≤ 1)
    (hsum : ∀ᵐ x ∂μ,
      Summable (fun i => Real.exp (-lam i) * ‖u i x‖ ^ 2))
    (hdiag : ∀ᵐ x ∂μ,
      (∑' i, Real.exp (-lam i) * ‖u i x‖ ^ 2) = heatKernel x)
    (hheat : ∀ᵐ x ∂μ,
      heatKernel x ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2)) :
    ∀ᵐ x ∂μ, (∑ i : Fin n, ‖u i.val x‖ ^ 2) ≤
      Real.exp 1 * (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
  have hcut' : ∀ i ∈ Finset.range n, lam i ≤ 1 :=
    fun i hi => hcut ⟨i, Finset.mem_range.mp hi⟩
  filter_upwards [heatDensity_le_ae (d := d) (u := u)
    hnonneg hcut' hsum hdiag hheat] with x hx
  have heq : (∑ i : Fin n, ‖u i.val x‖ ^ 2) =
      ∑ i ∈ Finset.range n, ‖u i x‖ ^ 2 := by
    refine Finset.sum_bij (fun i _ => (i : Fin n).val) ?_ ?_ ?_ ?_
    · exact fun i _ => Finset.mem_range.mpr i.isLt
    · exact fun i _ j _ hij => Fin.ext hij
    · intro j hj
      exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
    · exact fun _ _ => rfl
  exact heq.le.trans hx

end Gap
