-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Resolution
public import Gap.CapGeometry
public import Gap.UnitInputs
public import Gap.BallWeight

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d n : ℕ} {U : Set (Space d)} {μ : Measure (Space d)}

/-- Full surface measure and those restrictions used in the two-cap argument. -/
def Directions (μ : Measure (Space d)) : Prop :=
  μ = surface d ∨ ∃ (v : Space d) (τ : ℝ), ‖v‖ = 1 ∧ 0 < τ ∧ τ < 1/4 ∧ μ = caps v τ

theorem Directions.norm (h : Directions μ) : ∀ᵐ p ∂μ, ‖p‖ = 1 := by
  rcases h with rfl | ⟨v,τ,_,_,_,rfl⟩
  · exact surface_norm d
  · exact caps_norm v τ

theorem Directions.finite (h : Directions μ) : IsFiniteMeasure μ := by
  rcases h with rfl | ⟨v,τ,_,_,_,rfl⟩ <;> infer_instance

/-- Spectral data at the closed Dirichlet and open Neumann endpoints. -/
structure SpectralInput (d : ℕ) : Prop where
  dirichlet : ∀ {U : Set (Space d)}, Domain U → Nonempty (DirichletModes U)
  neumann : ∀ {U : Set (Space d)} {n}, Domain U → UnitRank U n → ∃ m ≤ n, Nonempty (LowModes U m)
  proj : ∀ {U : Set (Space d)} {n μ}, Domain U → UnitRank U n → Directions μ →
    ∃ m ≤ n, Nonempty (Projection U μ m)
  compact : ∀ {U : Set (Space d)} {μ}, Domain U → Directions μ → Nonempty (Resolution U μ)

/-- The common Fourier calculation on the full sphere and on both caps. -/
def TraceLaw (d : ℕ) : Prop :=
  ∀ {U : Set (Space d)} {μ}, Domain U → Directions μ → ∀ R : Resolution U μ,
    ZeroTrace U μ R.ev

/-- The operator estimate used below is tested only on normalized eigenvectors. -/
def CapEstimate (d : ℕ) : Prop :=
  ∀ H τ : ℝ, 0 < H → 0 < τ → τ < 1/4 → ∃ M : ℝ, 0 < M ∧
    ∀ (U : Set (Space d)) (v : Space d) (a : ℝ), Domain U → ‖v‖ = 1 →
      (∀ x ∈ U, a ≤ ⟪v,x⟫ ∧ ⟪v,x⟫ ≤ a + H) →
      ∀ R : Resolution U (caps v τ), ∀ i, |R.ev i| ≤ M

theorem hs_mass {v : Space d} {τ r c : ℝ} (hU : Domain U)
    (hv : ‖v‖ = 1) (ht : 0 < τ) (hr : r < τ/2) (hc : 0 < c)
    (hpush : ENNReal.ofReal c • volume.restrict (Metric.ball (τ • v) r) ≤
      diffMeasure (caps v τ)) (R : Resolution U (caps v τ)) :
    c * (τ^2/8)^2 * (∫ ξ in Metric.ball (τ • v) r, ‖X U ξ‖^2) ≤ ∑' i, R.ev i ^ 2 := by
  rw [R.hs hU (caps_norm v τ)]
  exact kernel_sq_integral_lower_bound (caps_norm v τ) (continuous_X hU.bounded)
    ⟨vol U, norm_X_le hU.bounded⟩ hc hr
    (by rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht, mul_one]) hpush

/-- Combining the comparison with Dirichlet modes and the independent volume estimate. -/
theorem volume_from_counts {A B C V : ℝ} {a n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcap : A * a ≤ B * ((n : ℝ) - a)) (hvol : C * V ≤ n) :
    A * C / (A+B) * V ≤ (n : ℝ) - a := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hA hB)]
  linarith only [hcap, mul_le_mul_of_nonneg_left hvol hA.le]

theorem slab_unit (hd : 2 ≤ d) (S : SpectralInput d) (T : TraceLaw d)
    (F : SubmersionInput d) (B : CapEstimate d) {H : ℝ} (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → Slab U H →
      GapBound U 1 (c * vol U) := by
  obtain ⟨τ,ht,ht',hsmall⟩ := small_tau hH
  obtain ⟨r,c,hr,hr',hc,hpush⟩ := caps_pushforward hd F ht ht'
  obtain ⟨C,hC,hmass⟩ := cap_mass hd ht hsmall hr
  obtain ⟨M,hM,hbound⟩ := B H τ hH ht ht'
  let A := c * (τ^2/8)^2 * C
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < 2*M^2 := by positivity
  have hN := Waves.neumannConstant_pos d
  refine ⟨A * Waves.neumannConstant d / (A + 2*M^2), by positivity, ?_⟩
  rintro U hU ⟨v,hv,a,hw⟩
  apply unit_gap_of_exact
  intro n hn
  have hμ : Directions (caps v τ) := Or.inr ⟨v,τ,hv,ht,ht',rfl⟩
  obtain ⟨R⟩ := S.compact hU hμ
  obtain ⟨m,hm,⟨P⟩⟩ := S.proj hU hn hμ
  obtain ⟨D⟩ := S.dirichlet hU
  obtain ⟨l,hl,⟨N⟩⟩ := S.neumann hU hn
  apply volume_from_counts hA hB _ ((N.count_le hU).trans (Nat.cast_le.mpr hl))
  calc
    _ = c * (τ^2/8)^2 * (C * closedCount U 1) := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmass U hU D v a hw) (by positivity)
    _ ≤ _ := hs_mass hU hv ht hr' hc (hpush v hv) R
    _ ≤ _ := (T hU hμ R).hs_bound P hM.le (hbound U v a hU hv hw R)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr hm) _) hB.le

/-- Slab conclusion under the displayed spectral, Fourier and chart hypotheses.
There is no perimeter condition. -/
theorem slab_of_estimates (hd : 2 ≤ d) (S : SpectralInput d) (T : TraceLaw d)
    (F : SubmersionInput d) (B : CapEstimate d) {H : ℝ} (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → ∀ k : ℝ, 0 < k →
      Slab U (H/k) → GapBound U k (c * vol U * k^d) := by
  obtain ⟨c,hc,h⟩ := slab_unit hd S T F B hH
  refine ⟨c,hc,fun U hU k hk hw => ?_⟩
  apply unit_to_frequency (spectralScaling d) hU hk
  simpa only [vol_dilate hk, mul_assoc] using h _ (hU.dilate hk) (hw.dilate hk)

end Gap
