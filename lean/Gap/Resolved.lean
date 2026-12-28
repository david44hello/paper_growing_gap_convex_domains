-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Infinite
public import Gap.TracePair
public import Gap.KernelSpectrum
public import Gap.Forms

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {U : Set (Space d)} {μ : Measure (Space d)}

theorem kernel_resolution (hd : 2 ≤ d) (hU : Domain U) (hμ : Directions μ) :
    Nonempty (Resolution U μ) := by
  let : IsFiniteMeasure μ := hμ.finite
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : Space d) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hμ.norm
  have hx : Continuous (indicatorTransform U) := continuous_X hU.bounded
  have hK : Continuous (fun t : Space d × Space d => kernel U t.1 t.2) := by
    unfold kernel
    fun_prop
  obtain ⟨T,hc,ha,hact⟩ := KernelSpectrum.hermitian_operator (kernel U)
    (isCompact_sphere _ _) hs hK.continuousOn (fun p _ q _ => kernel_hermitian U p q)
  obtain ⟨b,ev,eigen⟩ := KernelSpectrum.eigenbasis_nat T hc ha (hμ.infinite hd)
  exact ⟨⟨T,b,ev,hact,eigen⟩⟩

/-- A reducing subspace in a trial form domain suffices. Its rank need only
be bounded above by the full Neumann rank. -/
def FormInput (d : ℕ) : Prop :=
  ∀ {U : Set (Space d)} {n}, Domain U → UnitRank U n →
    ∃ m ≤ n, Nonempty (FormSpectrum U m)

theorem spectral_from_forms (hd : 2 ≤ d) (F : FormInput d)
    (M : ∀ {U : Set (Space d)}, Domain U → Nonempty (DirichletModes U)) : SpectralInput d where
  dirichlet := M
  neumann hU hn := by
    obtain ⟨m,hm,⟨S⟩⟩ := F hU hn
    exact ⟨m,hm,⟨S.lowModes⟩⟩
  proj hU hn hμ := by
    obtain ⟨m,hm,⟨S⟩⟩ := F hU hn
    exact ⟨m,hm,⟨S.projection hU hμ⟩⟩
  compact := kernel_resolution hd

end Gap
