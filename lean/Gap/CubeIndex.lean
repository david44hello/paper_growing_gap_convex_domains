-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.TrialSpectrum
public import Gap.CubePower
public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Fourier.SpectralBarron.CosineModes

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open TauCeti.PDE SpectralBarron

namespace Gap

variable {d R j : ℕ}

/-- The open unit cube is a nonempty bounded domain in every dimension. -/
theorem cube_domain (d : ℕ) : Domain (unitOpenCube d) :=
  ⟨isOpen_unitOpenCube d,
    (isCompact_unitClosedCube d).isBounded.subset (unitOpenCube_subset_unitClosedCube d),
    nonempty_unitOpenCube d⟩

/-- The variational set used in the definition of the j-th Neumann value
has an element. This uses the slab estimate on a slab containing U. -/
theorem trial_set_nonempty (hd : 2 ≤ d) {U : Set (Space d)} (hU : Domain U) (hj : 1 ≤ j) :
    {e : ℝ | 0 ≤ e ∧ ∃ m ≥ j, Trial U m e}.Nonempty := by
  have hpos := (first_pos hd hU).trans_le (dir_mono hd hU hj)
  have hnot : ¬ Upper U (dir U j) (j-1) := by
    intro hn
    have h := gap_one hd hU (slab_theorem hd) (Real.sqrt_pos.mpr hpos)
    unfold GapBound at h
    rw [Real.sq_sqrt hpos.le] at h
    have h' := h (j-1) hn
    have hdj : ((j-1:ℕ) : ℝ) ≤ closedCount U (dir U j) := by
      exact_mod_cast (Nat.sub_le j 1).trans (count_through hd hU)
    linarith
  unfold Upper at hnot
  push Not at hnot
  obtain ⟨m,e,he,_,ht,hm⟩ := hnot
  exact ⟨e,he,m,by omega,ht⟩

private theorem positive_mode_energy {x : Fin d → ℕ} (hx : x ∈ cubePos d R) :
    openBoxDirichletEigenvalue (fun _ => 0) (fun _ => 1) (fun i => x i - 1) ≤
      Real.pi^2 * (R:ℝ)^2 := by
  obtain ⟨hbound,hpos⟩ := mem_cubePos.mp hx
  rw [openBoxDirichletEigenvalue_def, mul_comm (Real.pi^2)]
  simp only [sub_zero,div_one,fun i => Nat.sub_add_cancel (hpos i),mul_pow,
    ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) (sq_nonneg _)

/-- In a monotone enumeration of the sine modes the last of the first
N positions has energy at most π² R², where N counts the positive
orthant lattice points in the closed ball of radius R. -/
theorem ordered_mode_le (e : ℕ ≃ (Fin d → ℕ))
    (he : Monotone (openBoxDirichletEigenvalue (fun _ => 0) (fun _ => 1) ∘ e))
    (hj : 1 ≤ (cubePos d R).card) :
    openBoxDirichletEigenvalue (fun _ => 0) (fun _ => 1) (e ((cubePos d R).card - 1)) ≤
      Real.pi^2 * (R:ℝ)^2 := by
  by_contra! h
  let ix (x : Fin d → ℕ) := e.symm (fun i => x i - 1)
  have hinj : Set.InjOn ix ↑(cubePos d R) := by
    intro x hx y hy hxy
    have heq := e.symm.injective hxy
    funext i
    have hx' := (mem_cubePos.mp hx).2 i
    have hy' := (mem_cubePos.mp hy).2 i
    have hi : x i - 1 = y i - 1 := congrFun heq i
    omega
  have hsub : Set.MapsTo ix ↑(cubePos d R) ↑(Finset.range ((cubePos d R).card - 1)) := by
    intro x hx
    apply Finset.mem_range.mpr
    by_contra! hle
    have hbad := h.trans_le (he hle)
    simp only [Function.comp_apply,ix,Equiv.apply_symm_apply] at hbad
    exact hbad.not_ge (positive_mode_energy hx)
  have hcard := Finset.card_le_card_of_injOn ix hsub hinj
  rw [Finset.card_range] at hcard
  omega

/-- Only one-sided spectral estimates are needed. At the last sine index
through π²R², a shift larger than the hyperplane bound takes the Neumann
value to at least π²(R²+1). -/
theorem cube_index_gap (hd : 2 ≤ d)
    (hD : ∃ e : ℕ ≃ (Fin d → ℕ),
      Monotone (openBoxDirichletEigenvalue (fun _ => 0) (fun _ => 1) ∘ e) ∧
      ∀ n, dir (unitOpenCube d) (n+1) ≤
        openBoxDirichletEigenvalue (fun _ => 0) (fun _ => 1) (e n))
    (hN : ∀ {m : ℕ} {e : ℝ}, Trial (unitOpenCube d) m e →
      e < Real.pi^2 * ((R:ℝ)^2 + 1) → m ≤ (cubeNonneg d R).card)
    {s : ℕ} (hj : 1 ≤ (cubePos d R).card) (hs : d * (R + 1) ^ (d - 1) < s) :
    dir (unitOpenCube d) (cubePos d R).card <
      mu (unitOpenCube d) ((cubePos d R).card + s) := by
  obtain ⟨e,horder,hdir⟩ := hD
  have hupper := (hdir ((cubePos d R).card-1)).trans (ordered_mode_le e horder hj)
  rw [Nat.sub_add_cancel hj] at hupper
  refine lt_of_le_of_lt hupper (lt_of_lt_of_le ?_ (le_csInf
    (trial_set_nonempty hd (cube_domain d) (show 1 ≤ (cubePos d R).card+s by omega))
    (a := Real.pi^2 * ((R:ℝ)^2+1)) ?_))
  · exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · rintro q ⟨_,m,hm,ht⟩
    by_contra! hlt
    have hcount := hN ht hlt
    have hgap := cube_card_excess_le hd R
    omega

end Gap
