-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CubePower
public import Gap.Definitions

@[expose] public noncomputable section

namespace Gap

/-- The nonnegative modes at radius `r + 1` exceed the positive modes at radius
`r` by at most the coordinate hyperplane bounds at the two radii. -/
theorem cube_shell {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    (cubeNonneg d (r + 1)).card ≤ (cubePos d r).card + 2 * d * (r + 2) ^ (d - 1) := by
  have hshift : (cubePos d (r + 1)).card ≤ (cubeNonneg d r).card := by
    let shift (x : Fin d → ℕ) (i : Fin d) := x i - 1
    have restore (x : Fin d → ℕ) (hx : x ∈ cubePos d (r + 1)) (i : Fin d) :
        shift x i + 1 = x i :=
      Nat.sub_add_cancel ((mem_cubePos.mp hx).2 i)
    refine Finset.card_le_card_of_injOn shift ?_ ?_
    · intro x hx
      apply mem_cubeNonneg.mpr
      by_cases hsum : ∑ i, shift x i ≤ r
      · exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _).trans
          (Nat.pow_le_pow_left hsum 2)
      · have hexpand : (∑ i, x i ^ 2) =
            (∑ i, shift x i ^ 2) + 2 * (∑ i, shift x i) + d := by
          calc
            _ = ∑ i, (shift x i + 1) ^ 2 := by simp only [restore x hx]
            _ = _ := by simp [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hr := (mem_cubePos.mp hx).1
        rw [hexpand, add_sq r 1, mul_one, one_pow] at hr
        omega
    · intro x hx z hz heq
      funext i
      rw [← restore x hx i, ← restore z hz i, heq]
  have hinner : (cubeNonneg d r).card - (cubePos d r).card ≤ d * (r + 2) ^ (d - 1) :=
    (cube_card_excess_le hd r).trans
      (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.le_succ (r + 1)) _))
  have houter : (cubeNonneg d (r + 1)).card - (cubePos d (r + 1)).card ≤
      d * (r + 2) ^ (d - 1) :=
    cube_card_excess_le hd (r + 1)
  rw [mul_assoc, two_mul]
  omega

end Gap
