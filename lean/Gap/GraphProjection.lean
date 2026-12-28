-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.RealCast
public import Gap.RankTransfer
public import Gap.PosPart
public import Gap.GraphRank
public import Gap.GraphWeak

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

namespace Graph

variable {d n : ℕ} {U : Set (Space d)}

theorem dimension_bound (hU : Domain U) (hn : Upper U 1 n)
    (Y : Submodule ℂ (H U))
    (hy : ∀ y ∈ Y, y ≠ 0 → 0 < (energy y y).re) :
    FiniteDimensional ℂ Y ∧ Module.finrank ℂ Y ≤ n := by
  let r := Y.subtype.restrictScalars ℝ
  refine complex_finrank_le_of_real_positive_index (realB U) realB_comm n ?_
    r (Complex.I • r) ?_
  · intro V hv hpos
    exact real_index_le hn (admissible_re hU) V (fun y hmem hne => by
      rw [← realB_apply]; exact hpos y hmem hne)
  · intro x hx
    change 0 < realB U x.val x.val + realB U (Complex.I • x.val) (Complex.I • x.val)
    rw [realB_complex]
    exact hy _ x.property (fun he => hx (Subtype.ext he))

structure Low (U : Set (Space d)) (m : ℕ) where
  proj : H U →ₗ[ℂ] (Fin m → ℂ)
  low : (Fin m → ℂ) →ₗ[ℂ] H U
  proj_low : ∀ a, proj (low a) = a
  complement : ∀ x, proj x = 0 → (energy x x).re ≤ 0
  orthogonal : ∀ x, proj x = 0 → ∀ y, energy (low y) x = 0
  S : Submodule ℂ (Mode U)
  [finite : FiniteDimensional ℂ S]
  rank : Module.finrank ℂ S = m
  intertwine : ∀ x, J U (low (proj x)) = (S.orthogonalProjectionOnto (J U x) : Mode U)

set_option maxHeartbeats 750000 in
theorem low_exists (hU : Domain U) (hn : Upper U 1 n) :
    ∃ m ≤ n, Nonempty (Low U m) := by
  obtain ⟨Y,hpos,hcomp,hproj⟩ := PosPart.exists_splitting_with_projection (H := H U) (L := Mode U) (J U)
  obtain ⟨hfin,hbound⟩ := dimension_bound hU hn Y hpos
  obtain ⟨Q,hQ,hker⟩ := hproj hfin
  let L := (J U).toLinearMap.comp Y.subtype
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h : 0 < (B U x.val x.val).re :=
      hpos _ x.property fun he => hne (Subtype.ext he)
    have h' : J U x.val = 0 := hx
    exact h.not_ge ((energy_le_mass x.val).trans (by simp [h']))
  let S := LinearMap.range L
  let e := (Module.finBasis ℂ Y).equivFun
  have h1 (x) (hx : e (Q x) = 0) := hcomp x ((hker x).mp (e.map_eq_zero_iff.mp hx))
  refine ⟨_,hbound,⟨{
    proj := e.toLinearMap.comp Q
    low := Y.subtype.comp e.symm.toLinearMap
    proj_low := ?_
    complement := fun x hx => (h1 x hx).1
    orthogonal := fun x hx a => (h1 x hx).2 _ (e.symm a).property
    S := S
    rank := LinearMap.finrank_range_of_inj hinj
    intertwine := ?_ }⟩⟩
  · intro a
    change e (Q (e.symm a).val) = a
    rw [hQ,e.apply_symm_apply]
  · intro x
    change J U (e.symm (e (Q x))).val = _
    rw [e.symm_apply_apply]
    have hr : J U x - L (Q x) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨y,rfl⟩
      change inner ℂ (J U y.val) (J U x - J U (Q x).val) = 0
      rw [← map_sub]
      exact (hker _).mp (by rw [map_sub, hQ, sub_self]) y.val y.property
    have hp := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hr
    let z : S := ⟨L (Q x), LinearMap.mem_range_self L (Q x)⟩
    rw [map_sub, sub_eq_zero] at hp
    have hz : S.orthogonalProjectionOnto (L (Q x)) = z :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
    rw [hp,hz]
    rfl

end Graph
end Gap
