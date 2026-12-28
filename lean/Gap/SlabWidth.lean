-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace Gap

theorem slab_of_contacts {d m : ℕ} {R : ℝ} (hr : 0 < R) (hm : m ≤ d + 1)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (n : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (hu : ∀ i, ‖n i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hone : ∑ i, a i = 1) (hzero : ∑ i, a i • n i = 0)
    (hs : ∀ i, ∀ x ∈ U, ⟪n i, x⟫ ≤ R) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
       ∀ x ∈ U, -(d : ℝ) * R ≤ ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ R := by
  have hmpos : 0 < m := by
    by_contra h
    have hmzero : m = 0 := by omega
    subst m
    simp at hone
  have hlarge : ∃ i : Fin m, 1 ≤ ((d : ℝ) + 1) * a i := by
    by_contra h
    push Not at h
    have hsum :
        (∑ i : Fin m, ((d : ℝ) + 1) * a i) <
          ∑ _i : Fin m, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i hi
        exact (h i).le
      · exact ⟨⟨0, hmpos⟩, Finset.mem_univ _, h ⟨0, hmpos⟩⟩
    have hmreal : (m : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast hm
    rw [← Finset.mul_sum, hone, mul_one] at hsum
    have hcard : (∑ _i : Fin m, (1 : ℝ)) = (m : ℝ) := by
      simp
    rw [hcard] at hsum
    linarith
  obtain ⟨i, hi⟩ := hlarge
  have hai : 0 < a i := by
    by_contra h
    have hai0 : a i = 0 := le_antisymm (le_of_not_gt h) (ha i)
    rw [hai0, mul_zero] at hi
    norm_num at hi
  refine ⟨n i, hu i, ?_⟩
  intro x hx
  have hinner : (∑ j : Fin m, a j * ⟪n j, x⟫) = 0 := by
    have h := congrArg
      (fun y : EuclideanSpace ℝ (Fin d) => ⟪y, x⟫) hzero
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h
  have hdef : (∑ j : Fin m, a j * (R - ⟪n j, x⟫)) = R := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hone, hinner,
      one_mul, sub_zero]
  have hsingle : a i * (R - ⟪n i, x⟫) ≤ R := by
    calc
      a i * (R - ⟪n i, x⟫) ≤
          ∑ j : Fin m, a j * (R - ⟪n j, x⟫) := by
        exact Finset.single_le_sum
          (fun j _ => mul_nonneg (ha j) (sub_nonneg.mpr (hs j x hx)))
          (Finset.mem_univ i)
      _ = R := hdef
  refine ⟨?_, hs i x hx⟩
  have hscaled : a i * (-(d : ℝ) * R) ≤ a i * ⟪n i, x⟫ := by
    nlinarith only [hsingle,
      mul_nonneg (sub_nonneg.mpr hi) (le_of_lt hr)]
  by_contra h
  have hlt : a i * ⟪n i, x⟫ < a i * (-(d : ℝ) * R) :=
    mul_lt_mul_of_pos_left (lt_of_not_ge h) hai
  exact (not_lt_of_ge hscaled) hlt

end Gap
