-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.PairAnalysis
public import Gap.WallCut
public import Gap.PatchOperator
public import Gap.Fixed

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {α : ℝ} {U : Set (Space d)}

def StripEstimate (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1/8 →
    ∀ n : Space d, ‖n‖ = 1 → (surface d).real (WallCut.strip δ n) ≤ C * δ

def PieceSupply (F : Set (Set (Space d))) (α : ℝ) : Prop :=
  ∀ δ η : ℝ, 0 < δ → δ < 1/8 → 0 < η → η < 1 →
    ∃ k : ℕ, ∀ U ∈ F, ∃ W : Boundary d, Represents U α W ∧ Nonempty (W.Pieces δ η k)

theorem convex_supply (h : ConvexSurfaceInput d α) : PieceSupply (convexFamily d) α := by
  intro δ η hδ _ _ _
  obtain ⟨k,hk⟩ := Boundary.uniform_convex_pieces d hδ
  refine ⟨k,fun U hu => ?_⟩
  obtain ⟨W,hw⟩ := h U hu
  obtain ⟨P,_⟩ := hk W hw.support η
  exact ⟨W,hw.toRepresents,⟨P⟩⟩

theorem fixed_supply (hU : Domain U) (h : FixedSurfaceInput U α) :
    PieceSupply (dilates U) α := by
  intro δ η hδ hδ' hη _
  obtain ⟨W,ht,_,hw⟩ := h
  obtain ⟨k,⟨P⟩⟩ := W.fixed_pieces hU ht hδ hδ' hη
  refine ⟨k,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨W.scaled r hr,hw r hr,⟨P.scaled hr⟩⟩

/-- Combine all the finite patch estimates with the trace loss at the wall.
The constants are chosen before the domain and eigenbasis. -/
theorem family_cutoff {F : Set (Set (Space d))} (hs : StripEstimate d)
    (hpatch : PatchBound d α) (hsupply : PieceSupply F α) :
    CutoffFamily F := by
  obtain ⟨C,hC,hstrip⟩ := hs
  refine ⟨_,WallCut.errorConst_pos (surface d) C,?_⟩
  intro δ η hδ hδ' hη hη'
  obtain ⟨k,hk⟩ := hsupply δ η hδ hδ' hη hη'
  let w := standardWindow hδ
  obtain ⟨M,hM,hop⟩ := hpatch hδ hδ' w k
  refine ⟨M,hM,?_⟩
  intro U hU R
  obtain ⟨W,hw,⟨P⟩⟩ := hk U hU
  obtain ⟨A,ha,hact⟩ := hop W η P
  let b : WallCut.Multiplier := ⟨w.b,w.smooth.continuous.measurable,w.bounds⟩
  rw [← hw.area_eq]
  exact WallCut.truncated_of_action (surface_norm d) R.basis
    W.normal.aemeasurable (ae_of_all _ W.unit) P.measurable_kept b hC hη.le (P.discard α)
    w.outside (hstrip δ hδ hδ') (kernel U) hw.gauss.kernel_eq R.form_basis ha hact

end Gap
