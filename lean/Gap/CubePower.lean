-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Cube

@[expose] public section

namespace Gap

open Filter

/-- Nonnegative orthant modes at squared frequency at most `R²`. The
coordinate box makes the set finite without changing the radial cutoff. -/
def cubeNonneg (d R : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (R + 1)).filter
    (fun x => ∑ i, (x i) ^ 2 ≤ R ^ 2)

/-- The Dirichlet modes in the same closed ball have all coordinates positive. -/
def cubePos (d R : ℕ) : Finset (Fin d → ℕ) :=
  (cubeNonneg d R).filter (fun x => ∀ i, 0 < x i)

variable {d R : ℕ}

theorem mem_cubeNonneg {x : Fin d → ℕ} :
    x ∈ cubeNonneg d R ↔ ∑ i, (x i) ^ 2 ≤ R ^ 2 := by
  rw [cubeNonneg, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_iff_right_of_imp ?_
  intro hx i
  have hi : (x i) ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (f := fun k => (x k) ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hx
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_left two_ne_zero).mp hi))

theorem mem_cubePos {x : Fin d → ℕ} :
    x ∈ cubePos d R ↔ (∑ i, (x i) ^ 2 ≤ R ^ 2) ∧ ∀ i, 0 < x i := by
  rw [cubePos, Finset.mem_filter, mem_cubeNonneg]

/-- A lower volume bound from the box `{1,…,n}^d` at radius `d * n`. -/
theorem cubePos_card_lower (d n : ℕ) :
    n ^ d ≤ (cubePos d (d * n)).card := by
  let B := Fintype.piFinset fun _ : Fin d => Finset.Icc 1 n
  have hB : B.card = n ^ d := by
    simp [B, Fintype.card_piFinset, Nat.card_Icc]
  rw [← hB]
  apply Finset.card_le_card
  intro x hx
  have hcoord (i : Fin d) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  refine mem_cubePos.mpr ⟨?_, fun i => (hcoord i).1⟩
  calc
    ∑ i, (x i) ^ 2 ≤ ∑ _i : Fin d, n ^ 2 :=
      Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hcoord i).2 _
    _ = d * n ^ 2 := by simp
    _ ≤ d ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (d * n) ^ 2 := (mul_pow _ _ _).symm

/-- The closed count excess consists of modes on coordinate hyperplanes. -/
theorem cube_card_excess_le (hd : 2 ≤ d) (R : ℕ) :
    (cubeNonneg d R).card - (cubePos d R).card ≤ d * (R + 1) ^ (d - 1) := by
  apply card_sub_card_pos_le hd (cubeNonneg d R)
  intro x hx i
  exact Nat.le_of_lt_succ (Finset.mem_range.mp
    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i))

variable {c β : ℝ}

/-- For `j ≥ n^d` and large `n`, the proposed shift beats the entire
hyperplane bound at radius `d * n`. We allow for the floor by bounding
the successor of the hyperplane bound before passing to real powers. -/
theorem cube_floor_gt_excess (hd : 2 ≤ d) (hc : 0 < c)
    (hβ : 1 - 1 / (d : ℝ) < β) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, n ^ d ≤ j →
      d * (d * n + 1) ^ (d - 1) < ⌊c * (j : ℝ) ^ β⌋₊ := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hexp : ((d - 1 : ℕ) : ℝ) < (d : ℝ) * β := by
    rw [Nat.cast_sub hd1, Nat.cast_one]
    convert mul_lt_mul_of_pos_left hβ hd0 using 1
    field_simp
  have hβ0 : 0 ≤ β := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans hexp.le) hd0
  let C := d * (d + 1) ^ (d - 1) + 1
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) * β - ((d - 1 : ℕ) : ℝ)))
      atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hexp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop ((C : ℝ) / c)] with n hn hlarge
  intro j hj
  have hbox : d * (d * n + 1) ^ (d - 1) + 1 ≤ C * n ^ (d - 1) := by
    dsimp [C]
    rw [add_mul, one_mul, mul_assoc, ← mul_pow]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [add_mul, one_mul]; omega) _))
      (one_le_pow₀ hn)
  apply Nat.lt_of_succ_le
  apply hbox.trans
  apply Nat.le_floor
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (n : ℝ) ^ d ≤ j := by exact_mod_cast hj
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    (C : ℝ) * (n : ℝ) ^ (d - 1) ≤
        (c * (n : ℝ) ^ ((d : ℝ) * β - ((d - 1 : ℕ) : ℝ))) * (n : ℝ) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hlarge) (by positivity)
    _ = c * ((n : ℝ) ^ d) ^ β := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hn0, sub_add_cancel,
        Real.rpow_mul hn0.le, Real.rpow_natCast]
    _ ≤ c * (j : ℝ) ^ β :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj' hβ0) hc.le

end Gap
