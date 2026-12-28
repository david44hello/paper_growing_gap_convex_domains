-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

/-- On a fixed coordinate hyperplane, restriction to the remaining
coordinates injects the lattice points into a box of dimension `d - 1`. -/
theorem card_zero_coord_le {d R : ℕ} (S : Finset (Fin d → ℕ))
    (hS : ∀ x ∈ S, ∀ i, x i ≤ R) (i : Fin d) :
    (S.filter (fun x => x i = 0)).card ≤ (R + 1) ^ (d - 1) := by
  classical
  let J := (Finset.univ : Finset (Fin d)).erase i
  let T := S.filter (fun x => x i = 0)
  let f : ↥T → (↥J → Fin (R + 1)) :=
    fun x j => ⟨x.val j.val, Nat.lt_succ_of_le
      (hS x.val (Finset.mem_filter.mp x.property).1 j.val)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext k
    by_cases hk : k = i
    · subst k
      have hx : x.val i = 0 := (Finset.mem_filter.mp x.property).2
      have hy : y.val i = 0 := (Finset.mem_filter.mp y.property).2
      exact hx.trans hy.symm
    · let j : ↥J := ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      exact congrArg Fin.val (congrFun hxy j)
  have hJ : Fintype.card ↥J = d - 1 := by
    rw [Fintype.card_coe]
    unfold J
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  calc
    T.card = Fintype.card ↥T := by rw [Fintype.card_coe]
    _ ≤ Fintype.card (↥J → Fin (R + 1)) :=
      Fintype.card_le_of_injective f hf
    _ = (R + 1) ^ (d - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, hJ]

/-- The union bound over the coordinate hyperplanes controls the number
of lattice points with at least one zero coordinate. -/
theorem card_any_zero_le {d R : ℕ} (_hd : 2 ≤ d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ x ∈ S, ∀ i, x i ≤ R) :
    (S.filter (fun x => ∃ i, x i = 0)).card ≤
      d * (R + 1) ^ (d - 1) := by
  classical
  let F : Fin d → Finset (Fin d → ℕ) :=
    fun i => S.filter (fun x => x i = 0)
  have hsub : S.filter (fun x => ∃ i, x i = 0) ⊆
      Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨hxS, i, hi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hxS, hi⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin d, (F i).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, (R + 1) ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact card_zero_coord_le S hS i
    _ = d * (R + 1) ^ (d - 1) := by simp

/-- The difference between the nonnegative and strictly positive
lattice-point counts is exactly the number of points on the coordinate
hyperplanes. -/
theorem card_sub_card_pos_eq_card_any_zero {d : ℕ}
    (S : Finset (Fin d → ℕ)) :
    S.card - (S.filter (fun x => ∀ i, 0 < x i)).card =
      (S.filter (fun x => ∃ i, x i = 0)).card := by
  classical
  have hcompl :
      S.filter (fun x => ¬ ∃ i, x i = 0) =
        S.filter (fun x => ∀ i, 0 < x i) := by
    ext x
    simp [Nat.pos_iff_ne_zero]
  have hpart :
      (S.filter (fun x => ∃ i, x i = 0)).card +
        (S.filter (fun x => ¬ ∃ i, x i = 0)).card = S.card := by
    apply Finset.card_filter_add_card_filter_not
  rw [hcompl] at hpart
  rw [← hpart, Nat.add_sub_cancel]

/-- Passing to strictly positive coordinates changes the lattice-point
count by at most `d * (R + 1) ^ (d - 1)`. -/
theorem card_sub_card_pos_le {d R : ℕ} (hd : 2 ≤ d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ x ∈ S, ∀ i, x i ≤ R) :
    S.card - (S.filter (fun x => ∀ i, 0 < x i)).card ≤
      d * (R + 1) ^ (d - 1) := by
  rw [card_sub_card_pos_eq_card_any_zero]
  exact card_any_zero_le hd S hS

/-- The corresponding absolute difference bound for real-valued
lattice-point counts. -/
theorem abs_card_sub_card_pos_le {d R : ℕ} (hd : 2 ≤ d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ x ∈ S, ∀ i, x i ≤ R) :
    |(S.card : ℝ) - ((S.filter (fun x => ∀ i, 0 < x i)).card : ℝ)| ≤
      (d : ℝ) * ((R : ℝ) + 1) ^ (d - 1) := by
  have hle : (S.filter (fun x => ∀ i, 0 < x i)).card ≤ S.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hle' : ((S.filter (fun x => ∀ i, 0 < x i)).card : ℝ) ≤
      (S.card : ℝ) := by
    exact_mod_cast hle
  rw [abs_of_nonneg (sub_nonneg.mpr hle'), ← Nat.cast_sub hle]
  exact_mod_cast card_sub_card_pos_le hd S hS

end Gap
