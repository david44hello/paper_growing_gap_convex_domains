-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CapBound
public import Gap.Fixed
public import Gap.ConjShifts
public import Gap.Submersion
public import Gap.Coordinate

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ}

/-- Theorem 1.3. Uniform in the domain and frequency for a fixed slab parameter.
The spectral data are supplied as hypotheses. -/
theorem slab (hd : 2 ≤ d) (S : SpectralInput d)
    {H : ℝ} (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → ∀ k : ℝ, 0 < k →
      Slab U (H/k) → GapBound U k (c * vol U * k^d) :=
  slab_of_estimates hd S (trace_law d) (submersionInput hd) (cap_estimate (chart_input hd)) hH

/-- Theorem 1.1, conditional on the slab inputs, convex geometry, the uniform
boundary cutoff estimates and the quantitative short-chord pairing estimate. -/
theorem convex (hd : 2 ≤ d) (S : SpectralInput d)
    (G : ConvexGeometry d)
    (A : CutoffFamily (convexFamily d)) (P : ChordPairing d) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      (∀ k : ℝ, 0 < k → dir U 1 ≤ k^2 → GapBound U k (c * area U * k^(d-1))) ∧
      ∀ j : ℕ, 1 ≤ j → mu U (j + ⌊c' * area U *
        ((j : ℝ) / vol U) ^ (1 - 1 / (d : ℝ))⌋₊) < dir U j := by
  obtain ⟨c,hc,h⟩ := convex_count hd S (trace_law d) G (slab hd S) A P
  exact ⟨c,shiftConstant d c,hc,shiftConstant_pos d hc,fun U hU hconv =>
    ⟨h U hU hconv,fun _ hj => strict_shift hd hU hc (h U hU hconv) hj⟩⟩

/-- Theorem 1.2, conditional on the slab inputs and the two estimates for
dilates of a fixed finite-perimeter domain. The constant may depend on U. -/
theorem fixed (hd : 2 ≤ d) (S : SpectralInput d)
    (A : ∀ U : Set (Space d), Domain U → variation U < ⊤ → CutoffFamily (dilates U))
    (P : ∀ U : Set (Space d), Domain U → variation U < ⊤ → FixedPairing U)
    (U : Set (Space d)) (hU : Domain U) (hP : variation U < ⊤) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) :=
  fixed_of_pairing hd S (trace_law d) (slab hd S) hU (A U hU hP) (P U hU hP)

/-- Trial spaces at arbitrarily high dimension follow already from the
positive slab gap and divergence of the closed Dirichlet count. -/
theorem mu_mono (hd : 2 ≤ d) (V : SlabConclusion d)
    {U : Set (Space d)} (hU : Domain U) : Monotone (mu U) := by
  intro i j hij
  by_cases hj : j = 0
  · have : i = j := by omega
    rw [this]
  have hpos := (first_pos hd hU).trans_le (dir_mono hd hU (show 1 ≤ j by omega))
  have hnot : ¬ Upper U (dir U j) (j-1) := by
    intro hn
    have h := gap_one hd hU V (Real.sqrt_pos.mpr hpos)
    unfold GapBound at h
    rw [Real.sq_sqrt hpos.le] at h
    have h' := h (j-1) hn
    have hdj : ((j-1:ℕ) : ℝ) ≤ closedCount U (dir U j) := by
      exact_mod_cast (Nat.sub_le j 1).trans (count_through hd hU)
    linarith
  unfold Upper at hnot
  push Not at hnot
  obtain ⟨m,e,he,_,ht,hm⟩ := hnot
  unfold mu
  apply csInf_le_csInf
  · exact ⟨0,fun _ hx => hx.1⟩
  · exact ⟨e,he,m,by omega,ht⟩
  · rintro r ⟨hr,a,ha,htr⟩
    exact ⟨hr,a,hij.trans ha,htr⟩

end Gap
