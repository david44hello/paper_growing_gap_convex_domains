-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Results
public import Gap.GeneralCutoff
public import Gap.Capture
public import Gap.Strip

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {α : ℝ}

/-- Theorem 1.1 without assuming either the trace estimate or the index comparison.
The local spectral and surface data, nonstationary phase and normalized
half-space formula enter explicitly. -/
theorem convex_of_surface (hd : 2 ≤ d) (S : SpectralInput d)
    (G : ConvexGeometry d)
    (hα : 0 < α) (A : ConvexSurfaceInput d α)
    (N : SurfaceForm.NonstationaryPhase (surface d)) (D : DoublePhase d) (L : OneFlux d) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      (∀ k : ℝ, 0 < k → dir U 1 ≤ k^2 → GapBound U k (c * area U * k^(d-1))) ∧
      ∀ j : ℕ, 1 ≤ j → mu U (j + ⌊c' * area U *
        ((j : ℝ) / vol U) ^ (1 - 1 / (d : ℝ))⌋₊) < dir U j := by
  have hpatch : PatchBound d α := @patch_bound d α hα N
  exact convex hd S G (family_cutoff (strip_bound hd) hpatch (convex_supply A))
    (capture_convex hd hpatch A D L)

/-- Theorem 1.2 from a measure-theoretic boundary with De Giorgi limits.
The cap argument covers bounded frequencies. The boundary test uses
two choices of cutoff and discarded measure at high frequency. -/
theorem fixed_of_surface (hd : 2 ≤ d) (S : SpectralInput d)
    (hα : 0 < α)
    (A : ∀ U : Set (Space d), Domain U → variation U < ⊤ → FixedSurfaceInput U α)
     (N : SurfaceForm.NonstationaryPhase (surface d))
    (D : DoublePhase d) (L : OneFlux d) (U : Set (Space d)) (hU : Domain U)
    (hP : variation U < ⊤) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) := by
  have hpatch : PatchBound d α := @patch_bound d α hα N
  exact fixed hd S
    (fun V hV hfin => family_cutoff (strip_bound hd) hpatch (fixed_supply hV (A V hV hfin)))
    (fun V hV hfin => capture_fixed hd hpatch hV (A V hV hfin) D L) U hU hP

end Gap
