-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CubePower
public import Gap.Definitions

@[expose] public noncomputable section

namespace Gap

/-- Consecutive integer radii bracket every positive index in the count of
positive orthant modes. -/
theorem cube_bracket {d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) :
    ∃ r : ℕ, (cubePos d r).card < j ∧ j ≤ (cubePos d (r + 1)).card := by
  have hd0 : 0 < d := by omega
  have hex : ∃ R : ℕ, j ≤ (cubePos d R).card :=
    ⟨d * j, (le_self_pow₀ hj hd0.ne').trans (cubePos_card_lower d j)⟩
  have hpos : 1 ≤ Nat.find hex := by
    apply (Nat.find_pos hex).mpr
    intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hj.trans h)
    obtain ⟨hball, hxpos⟩ := mem_cubePos.mp hx
    have hsum : 0 < ∑ i, (x i) ^ 2 :=
      Finset.sum_pos (fun i _ => pow_pos (hxpos i) _) ⟨⟨0, hd0⟩, Finset.mem_univ _⟩
    exact hsum.not_ge (by simpa using hball)
  refine ⟨Nat.find hex - 1, lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hpos one_pos)), ?_⟩
  rw [Nat.sub_add_cancel hpos]
  exact Nat.find_spec hex

/-- If radius `r` contains fewer than `j` positive modes, twice the hyperplane
bound at radius `r + 1` is at most a dimensional constant times `j ^ (1 - 1 / d)`. -/
theorem cube_scale {d j r : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) (h : (cubePos d r).card < j) :
    ((2 * d * (r + 2) ^ (d - 1) : ℕ) : ℝ) ≤
      2 * (d : ℝ) * (2 * (d : ℝ) + 2) ^ (d - 1) * (j : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hd0 : 0 < d := by omega
  let n := r / d
  have hsub : cubePos d (d * n) ⊆ cubePos d r := by
    intro x hx
    obtain ⟨hball, hpos⟩ := mem_cubePos.mp hx
    exact mem_cubePos.mpr ⟨hball.trans (Nat.pow_le_pow_left (Nat.mul_div_le r d) 2), hpos⟩
  have hn : n ^ d < j :=
    (cubePos_card_lower d n).trans_lt ((Finset.card_le_card hsub).trans_lt h)
  let t := (j : ℝ) ^ (d : ℝ)⁻¹
  have hnt : (n : ℝ) ≤ t := by
    unfold t
    rw [Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg n) (Nat.cast_nonneg j)
      (Nat.cast_pos.mpr hd0), Real.rpow_natCast]
    exact_mod_cast hn.le
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hj) (by positivity)
  have hr : r < (n + 1) * d := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self n)
  have hradius : (r : ℝ) + 2 ≤ (2 * (d : ℝ) + 2) * t := by
    calc
      (r : ℝ) + 2 ≤ ((n : ℝ) + 1) * d + 2 := by exact_mod_cast Nat.add_le_add_right hr.le 2
      _ ≤ (t + t) * d + 2 * t :=
        add_le_add (mul_le_mul_of_nonneg_right (add_le_add hnt ht) (Nat.cast_nonneg d))
          (le_mul_of_one_le_right (by norm_num) ht)
      _ = (2 * (d : ℝ) + 2) * t := by ring
  have hpow : (j : ℝ) ^ (1 - 1 / (d : ℝ)) = t ^ (d - 1) := by
    unfold t
    rw [one_div, ← Real.rpow_mul_natCast (Nat.cast_nonneg j), Nat.cast_sub hd0,
      Nat.cast_one, mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd0.ne'), mul_one]
  push_cast
  rw [hpow, mul_assoc (2 * (d : ℝ)), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hradius _) (by positivity)

end Gap
