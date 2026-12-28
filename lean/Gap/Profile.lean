-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions
public import Gap.Flux
public import Gap.Reflection
public import Gap.Stationary

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

/-- A smooth normal cutoff, including the two endpoints of the transition. -/
structure Window (δ : ℝ) where
  b : ℝ → ℝ
  smooth : ContDiff ℝ ∞ b
  even : Function.Even b
  bounds : ∀ t, b t ∈ Icc (0:ℝ) 1
  vanish : ∀ t, |t| ≤ δ → b t = 0
  outside : ∀ t, 2*δ ≤ |t| → b t = 1

def standardWindow {δ : ℝ} (hd : 0 < δ) : Window δ :=
  let J : ContDiffBump (0:ℝ) := ⟨δ,2*δ,hd,by linarith⟩
  { b := fun t => 1 - J t
    smooth := contDiff_const.sub J.contDiff
    even := fun t => congrArg (fun x : ℝ => 1 - x) (J.neg t)
    bounds := fun _ => ⟨sub_nonneg.mpr J.le_one,sub_le_self _ J.nonneg⟩
    vanish := fun t ht => by
      rw [J.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq] using ht),sub_self]
    outside := fun t ht => by
      rw [J.zero_of_le_dist (by simpa [Real.dist_eq] using ht),sub_zero] }

def annularBump : ContDiffBump (2:ℝ) := ⟨1/4, 3/4, by norm_num, by norm_num⟩

/-- Using the squared radius makes the smoothness at the origin immediate. -/
def radial (r : ℝ) := annularBump (r^2)

theorem radial_cont : Continuous radial :=
  annularBump.continuous.comp (continuous_id.pow 2)

theorem radial_nonneg (r : ℝ) : 0 ≤ radial r := annularBump.nonneg

theorem radial_pos : 0 < radial (Real.sqrt 2) := by
  unfold radial
  rw [Real.sq_sqrt (by norm_num), annularBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self annularBump.rIn_pos.le)]
  exact one_pos

theorem radial_support {r : ℝ} (hr : 0 ≤ r) (hne : radial r ≠ 0) :
    1 ≤ r ∧ r ≤ Real.sqrt 3 := by
  have h : |r^2 - 2| < 3/4 := by
    rw [← Real.dist_eq]
    exact lt_of_not_ge (fun h => hne (annularBump.zero_of_le_dist h))
  have := abs_lt.mp h
  exact ⟨by nlinarith,(Real.le_sqrt hr (by norm_num)).mpr (by linarith)⟩

def window₀ : Window (1/16) := standardWindow (by norm_num)

def flux (d : ℕ) := halfSpaceFlux (d-1) radial window₀.b

theorem flux_pos {d : ℕ} (hd : 2 ≤ d) : 0 < flux d :=
  halfSpaceFlux_pos (by omega : 1 ≤ d-1) radial_cont radial_nonneg radial_pos
    window₀.smooth.continuous (fun t h => window₀.outside t (by linarith))

variable {d : ℕ}

def amplitude (p : Space d × Space d × Space d) : ℝ :=
  pairingAmplitude radial window₀.b p.1 p.2.1 p.2.2

theorem amplitude_smooth (d : ℕ) : ContDiff ℝ ∞ (amplitude (d := d)) := by
  unfold amplitude pairingAmplitude pairingFieldAmplitude radial
  have hb := window₀.smooth
  have hw : ContDiff ℝ ∞ (fun t : ℝ => annularBump t) := annularBump.contDiff
  simp only [← real_inner_self_eq_norm_sq]
  have hn : ContDiff ℝ ∞ (fun p : Space d × Space d × Space d => p.1) := contDiff_fst
  have hp : ContDiff ℝ ∞ (fun p : Space d × Space d × Space d => p.2.1) := contDiff_snd.fst
  have hq : ContDiff ℝ ∞ (fun p : Space d × Space d × Space d => p.2.2) := contDiff_snd.snd
  have h := hq.sub hp
  have hs := h.inner ℝ h
  exact (((((hw.comp hs).mul (h.inner ℝ hn)).mul (hb.comp (hp.inner ℝ hn))).mul
    (hb.comp (hq.inner ℝ hn))).div_const 4).mul hs

/-- Either pole of the phase is excluded on the closed support. -/
theorem amplitude_gradient (n v p q : Space d) (hv : ‖v‖ = 1) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1)
    (hs : (p,q) ∈ tsupport (fun t : Space d × Space d => amplitude (n,t))) :
    (1:ℝ)/2 ≤ ‖v - ⟪v,p⟫ • p‖^2 + ‖v - ⟪v,q⟫ • q‖^2 := by
  let D := {t : Space d × Space d | 1 ≤ ‖t.1 - t.2‖ ∧ ‖t.1 - t.2‖ ≤ Real.sqrt 3}
  have hc : IsClosed D := by
    have h := (continuous_fst.sub continuous_snd :
      Continuous (fun t : Space d × Space d => t.1 - t.2)).norm
    exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)
  have hmem : (p,q) ∈ D := by
    refine closure_minimal (s := Function.support
      (fun t : Space d × Space d => amplitude (n,t))) ?_ hc hs
    intro t ht
    apply radial_support (norm_nonneg _)
    intro hz
    apply ht
    simp [amplitude, pairingAmplitude, pairingFieldAmplitude, norm_sub_rev t.2 t.1,hz]
  exact double_spherical_gradient_lower_bound hp hq hv hmem.1 hmem.2

end Gap
