-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

/-! The graph space is the closure of smooth jets inside the product of
the ambient L² spaces on U. On arbitrary open sets this can be smaller
than the full weak form domain. We use only the inclusion into that domain. -/
namespace Graph

variable {d : ℕ} {U : Set (Space d)}

abbrev Mode (U : Set (Space d)) := Lp ℂ 2 (volume.restrict U)
abbrev Ambient (U : Set (Space d)) :=
  WithLp 2 (Mode U × PiLp 2 (fun _ : Fin d => Mode U))

def val (z : Ambient U) : Mode U := z.ofLp.1
def grad (z : Ambient U) (i : Fin d) : Mode U := z.ofLp.2 i

structure Jet (U : Set (Space d)) (f : Space d → ℂ) (z : Ambient U) : Prop where
  value : ∀ᵐ x ∂volume.restrict U, val z x = f x
  deriv : ∀ i, ∀ᵐ x ∂volume.restrict U,
    grad z i x = fderiv ℝ f x (EuclideanSpace.single i 1)

def smoothJets (U : Set (Space d)) : Set (Ambient U) :=
  {z | ∃ f : Space d → ℂ, ContDiff ℝ 2 f ∧ Jet U f z}

def space (U : Set (Space d)) : Submodule ℂ (Ambient U) :=
  (Submodule.span ℂ (smoothJets U)).topologicalClosure

abbrev H (U : Set (Space d)) := ↥(space U)

instance instCompleteH (U : Set (Space d)) : CompleteSpace (H U) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def J (U : Set (Space d)) : H U →L[ℂ] Mode U where
  toFun x := val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by unfold val; fun_prop

def energy (x y : H U) : ℂ :=
  2 * inner ℂ (J U x) (J U y) - inner ℂ x y

def realForm (x y : H U) : ℝ :=
  (∫ p in U, (J U x p).re * (J U y p).re) -
    ∑ i, ∫ p in U, (grad x.val i p).re * (grad y.val i p).re

end Graph
end Gap
