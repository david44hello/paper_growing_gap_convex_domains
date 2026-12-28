-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace Gap

theorem shift_count {d j a n : ℕ} {C c V P k : ℝ}
    (hd : 2 ≤ d) (hC : 0 < C) (hc : 0 < c) (hV : 0 < V)
    (hP : 0 ≤ P) (hk : 0 < k) (hj : j ≤ a)
    (hheat : (j : ℝ) ≤ C * V * k ^ d)
    (hgap : c * P * k ^ (d-1) ≤ (n : ℝ) - a) :
    j + ⌊(c / C ^ (1 - 1 / (d : ℝ))) * P *
       ((j : ℝ) / V) ^ (1 - 1 / (d : ℝ))⌋₊ ≤ n := by
  let α : ℝ := 1 - 1 / (d : ℝ)
  have hd_one : 1 ≤ d := by omega
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hd_one_real : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd_one
  have hα : 0 ≤ α := by
    have hdiv : (1 : ℝ) / (d : ℝ) ≤ 1 :=
      (div_le_iff₀ hd_pos).2 (by simpa using hd_one_real)
    dsimp [α]
    linarith
  have hJ : 0 ≤ (j : ℝ) / V :=
    div_nonneg (Nat.cast_nonneg j) hV.le
  have hheat' : (j : ℝ) / V ≤ C * k ^ d := by
    apply (div_le_iff₀ hV).2
    calc
      (j : ℝ) ≤ C * V * k ^ d := hheat
      _ = (C * k ^ d) * V := by ring
  have hexp : (d : ℝ) * α = ((d - 1 : ℕ) : ℝ) := by
    dsimp [α]
    rw [Nat.cast_sub hd_one, Nat.cast_one]
    field_simp [ne_of_gt hd_pos]
  have hkpow : (k ^ d) ^ α = k ^ (d - 1) := by
    calc
      (k ^ d) ^ α = (k ^ (d : ℝ)) ^ α := by
        rw [Real.rpow_natCast]
      _ = k ^ ((d : ℝ) * α) := by
        rw [Real.rpow_mul hk.le]
      _ = k ^ ((d - 1 : ℕ) : ℝ) := by rw [hexp]
      _ = k ^ (d - 1) := by rw [Real.rpow_natCast]
  have hpow : ((j : ℝ) / V) ^ α ≤ C ^ α * k ^ (d - 1) := by
    calc
      ((j : ℝ) / V) ^ α ≤ (C * k ^ d) ^ α :=
        Real.rpow_le_rpow hJ hheat' hα
      _ = C ^ α * (k ^ d) ^ α := by
        rw [Real.mul_rpow hC.le (pow_nonneg hk.le d)]
      _ = C ^ α * k ^ (d - 1) := by rw [hkpow]
  have hCα : 0 < C ^ α := Real.rpow_pos_of_pos hC α
  have hcoeff : 0 ≤ (c / C ^ α) * P :=
    mul_nonneg (div_nonneg hc.le hCα.le) hP
  have hbound :
      (c / C ^ α) * P * ((j : ℝ) / V) ^ α ≤
        c * P * k ^ (d - 1) := by
    calc
      (c / C ^ α) * P * ((j : ℝ) / V) ^ α ≤
          ((c / C ^ α) * P) * (C ^ α * k ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hpow hcoeff
      _ = (c * P * k ^ (d - 1)) * (C ^ α / C ^ α) := by ring
      _ = c * P * k ^ (d - 1) := by
        rw [div_self (ne_of_gt hCα), mul_one]
  have hnonneg : 0 ≤ (c / C ^ α) * P * ((j : ℝ) / V) ^ α := by
    positivity
  have hfloor :
      (⌊(c / C ^ α) * P * ((j : ℝ) / V) ^ α⌋₊ : ℝ) ≤
        c * P * k ^ (d - 1) :=
    (Nat.floor_le hnonneg).trans hbound
  have hja : (j : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast hj
  have hfinal :
      (j : ℝ) +
        (⌊(c / C ^ α) * P * ((j : ℝ) / V) ^ α⌋₊ : ℝ) ≤
          (n : ℝ) := by
    linarith only [hfloor, hgap, hja]
  change j + ⌊(c / C ^ α) * P * ((j : ℝ) / V) ^ α⌋₊ ≤ n
  exact_mod_cast hfinal

end Gap
