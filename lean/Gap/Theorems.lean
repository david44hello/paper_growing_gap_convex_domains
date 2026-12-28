-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Assembly
public import Gap.Half
public import Gap.Resolved
public import Gap.DirModes
public import Gap.Position
public import Gap.Interval
public import Gap.Inball

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {α : ℝ}

theorem convex_geometry (hd : 2 ≤ d) (A : ConvexSurfaceInput d α) : ConvexGeometry d where
  contacts := contacts_of_convex hd
  interval := interval hd
  wall := by
    intro U hU hc x
    obtain ⟨W,h⟩ := A U ⟨hU,hc⟩
    have hh := position_integrable_and_divergence hU.isOpen hU.bounded W.bounded (W.carried α)
      W.normal W.unit h.gauss x
    exact ⟨{
      σ := W.measure α
      normal := W.N
      total := h.area_eq
      support := h.planes.mono fun y hy => ⟨W.unit y,hy⟩
      integrable := hh.1
      divergence := hh.2 }⟩

theorem spectral_data (hd : 2 ≤ d) (F : FormInput d) : SpectralInput d :=
  spectral_from_forms hd F (dirichlet_modes hd)

/-- Theorem 1.3 for every positive slab parameter, given the energy-form spectral
decomposition. No geometric regularity or finite-perimeter hypothesis on U. -/
theorem slab_gap (hd : 2 ≤ d) (F : FormInput d) {H : ℝ} (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → ∀ k : ℝ, 0 < k →
      Slab U (H/k) → GapBound U k (c * vol U * k^d) :=
  slab hd (spectral_data hd F) hH

/-- Theorem 1.1, including both endpoints of the count comparison and all
ranks of the strict shift. Given spectral decomposition, the boundary
representation and area formula on convex domains, and nonstationary phase. -/
theorem convex_gap (hd : 2 ≤ d) (F : FormInput d) (hα : 0 < α)
    (A : ConvexSurfaceInput d α) (N : SurfaceForm.NonstationaryPhase (surface d))
    (D : DoublePhase d) (H : DoubleCos d) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      (∀ k : ℝ, 0 < k → dir U 1 ≤ k^2 → GapBound U k (c * area U * k^(d-1))) ∧
      ∀ j : ℕ, 1 ≤ j → mu U (j + ⌊c' * area U *
        ((j : ℝ) / vol U) ^ (1 - 1 / (d : ℝ))⌋₊) < dir U j :=
  convex_of_surface hd (spectral_data hd F) (convex_geometry hd A) hα A N D (one_flux hd H)

/-- Theorem 1.2. The positive constant can depend on the domain and works for
every positive frequency. Given spectral decomposition, the reduced-boundary
representation and tangent limits, and nonstationary phase. -/
theorem fixed_gap (hd : 2 ≤ d) (F : FormInput d) (hα : 0 < α)
    (A : ∀ U : Set (Space d), Domain U → variation U < ⊤ → FixedSurfaceInput U α)
    (N : SurfaceForm.NonstationaryPhase (surface d)) (D : DoublePhase d) (H : DoubleCos d)
    (U : Set (Space d)) (hU : Domain U) (hP : variation U < ⊤) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) :=
  fixed_of_surface hd (spectral_data hd F) hα A N D (one_flux hd H) U hU hP

/-- Convex case of Conjecture 1 with the stated normalization, given the
inputs of Theorem 1.1 and the Euclidean isoperimetric inequality. -/
theorem convex_shift (hd : 2 ≤ d) (F : FormInput d) (hα : 0 < α)
    (A : ConvexSurfaceInput d α) (N : SurfaceForm.NonstationaryPhase (surface d))
    (D : DoublePhase d) (H : DoubleCos d)
    (hiso : ∀ U : Set (Space d), Domain U → Convex ℝ U →
      (d:ℝ) * shiftOmega d ^ (1/(d:ℝ)) * (vol U) ^ (1-1/(d:ℝ)) ≤ area U) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * ((d:ℝ) * shiftOmega (d-1) /
          (2 * shiftOmega d ^ (1 - 2/(d:ℝ)))) * (j:ℝ) ^ (1-1/(d:ℝ))⌋₊) < dir U j := by
  obtain ⟨_,c,_,hc,h⟩ := convex_gap hd F hα A N D H
  obtain ⟨hp,hb,hs⟩ := dimension_shift hd hc
  refine ⟨_,hp,hb,?_⟩
  intro U hU hconv j hj
  exact hs j (mu U) (dir U) _ _ hj (mu_mono hd (slab_gap hd F) hU) hU.volume_pos
    (hiso U hU hconv) ((h U hU hconv).2 j hj)

/-- Planar Conjecture 2 with a constant at most one half, given the inputs
of Theorem 1.1 in dimension two. -/
theorem planar_gap (F : FormInput 2) (hα : 0 < α)
    (A : ConvexSurfaceInput 2 α) (N : SurfaceForm.NonstationaryPhase (surface 2))
    (D : DoublePhase 2) (H : DoubleCos 2) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1/2 ∧ ∀ U : Set (Space 2), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * area U * Real.sqrt ((j:ℝ)/(Real.pi * vol U))⌋₊) < dir U j := by
  obtain ⟨_,c,_,hc,h⟩ := convex_gap le_rfl F hα A N D H
  obtain ⟨hp,hb,hs⟩ := planar_shift hc
  refine ⟨_,hp,hb,?_⟩
  intro U hU hconv j hj
  have hshift := (h U hU hconv).2 j hj
  rw [Real.sqrt_eq_rpow]
  exact hs j (mu U) (dir U) _ _ hj (mu_mono le_rfl (slab_gap le_rfl F) hU) (area_nonneg U)
    hU.volume_pos (by simpa only [Nat.cast_ofNat] using hshift)

end Gap
