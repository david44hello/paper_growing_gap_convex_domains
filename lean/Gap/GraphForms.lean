-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.GraphProjection
public import Gap.GraphCombine
public import Gap.Resolved

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

namespace Graph
variable {d n : ℕ} {U : Set (Space d)}

/-- The graph of smooth restrictions supplies all projections needed in the
index proof. Its positive rank is bounded by the variational Neumann count
even if smooth restrictions are not dense in the full form domain. -/
theorem spectrum_of_core (hd : 2 ≤ d) (hU : Domain U) (hn : Upper U 1 n)
    (u : Fin (closedCount U 1) → H U)
    (ho : Orthonormal ℂ (fun i => J U (u i)))
    (he : ∀ i j, energy (u i) (u j) =
        if i = j then ((1 - HeatDomain.eigenvalue U i.val : ℝ) : ℂ) else 0)
    (hu : ∀ i, u i ∈ closure (core U)) :
    ∃ m ≤ n, Nonempty (FormSpectrum U m) := by
  obtain ⟨m,hm,⟨P⟩⟩ := low_exists hU hn
  let : FiniteDimensional ℂ P.S := P.finite
  let Z := extend hU.isOpen.measurableSet
  have hdiag := combine_nonneg (e := fun i : Fin (closedCount U 1) =>
    1 - HeatDomain.eigenvalue U i.val) he (fun i => sub_nonneg.mpr (eigenvalue_of_count hd hU i))
  refine ⟨m,hm,⟨{
    E := H U
    B := B U
    hermitian := hermitian U
    dir := combine u
    through := hdiag
    proj := P.proj
    low := P.low
    proj_low := P.proj_low
    complement := P.complement
    orthogonal := P.orthogonal
    res := res hU
    res_add := res_add hU
    res_smul := res_smul hU
    form := res_form hU
    ext := Z.comp ((J U).toLinearMap.comp (combine u))
    faithful := (extend_inj hU.isOpen.measurableSet).comp (combine_injective ho)
    parts := fun a f hf => energy_extend hU f hf _ (combine_mem hu a)
    S := P.S
    rank := P.rank
    embed := (J U).toLinearMap
    test_eq := res_value hU
    low_energy := fun y => energy_le_mass _
    intertwine := P.intertwine
  }⟩⟩

end Graph
end Gap
