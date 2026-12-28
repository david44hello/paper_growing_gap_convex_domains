-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Slab
public import Gap.PairKernel
public import Gap.Flux

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {U : Set (Space d)}

/-- An integrable weight and a family of isometries give the displayed trace pairing.
The bound controls the product of the L¹ norm of the weight and the operator norm. -/
structure PairTest {U : Set (Space d)} (R : Resolution U (surface d)) (M I : ℝ) where
  A : Density (surface d) →L[ℂ] Density (surface d)
  phase : Space d → Density (surface d) ≃ₗᵢ[ℂ] Density (surface d)
  weight : Space d → ℂ
  weight_int : Integrable weight
  orbit : ∀ i, AEStronglyMeasurable (fun ξ => phase ξ (R.basis i)) volume
  bound : (∫ ξ, ‖weight ξ‖) * ‖A‖ ≤ M
  trace : I = (∑' i, (R.ev i : ℂ) *
    ∫ ξ, weight ξ * inner ℂ (phase ξ (R.basis i)) (A (phase ξ (R.basis i)))).re

theorem PairTest.duality {R : Resolution U (surface d)} {M I : ℝ}
    (test : PairTest R M I) (h : Summable R.ev) : I ≤ M * ∑' i, |R.ev i| := by
  have hb := (trace_pairing_fourier_bound (μ := volume) test.A test.phase h
    R.basis.orthonormal.1 test.weight_int test.orbit (fun _ => rfl)).2.2.2
  rw [test.trace]
  exact (Complex.re_le_norm _).trans (hb.trans
    (mul_le_mul_of_nonneg_right test.bound (tsum_nonneg fun _ => abs_nonneg _)))

theorem cutoff_choice {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < 1/8 ∧ 0 < η ∧ η < 1 ∧
      C * (η + Real.sqrt δ) ≤ ε := by
  let η := min (1/4 : ℝ) (ε/(2*C))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := min_le_left _ _
  refine ⟨η^2,η,by positivity,by nlinarith,hη,by linarith,?_⟩
  rw [Real.sqrt_sq hη.le]
  have h := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (show η ≤ ε/(2*C) from min_le_right _ _)
  linarith

/-- F ranges over the sets to be tested. For convex domains F can contain all
such domains, while for a fixed rough domain it contains its dilates only. -/
def CutoffFamily (F : Set (Set (Space d))) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ η : ℝ, 0 < δ → δ < 1/8 → 0 < η → η < 1 →
    ∃ M : ℝ, 0 < M ∧ ∀ U ∈ F, ∀ R : Resolution U (surface d),
      Truncated R.ev M (C * (η + Real.sqrt δ) * area U)

/-- Choose the finer truncation after fixing a trace lower bound b.
Its operator norm is independent of the member of F. -/
theorem index_from_test (S : SpectralInput d) (T : TraceLaw d)
    {F : Set (Set (Space d))} (hcut : CutoffFamily F)
    {B m : ℝ} (hB : 0 < B) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ U ∈ F, Domain U →
      (∀ R : Resolution U (surface d), ∃ I : ℝ, m * area U ≤ I ∧ Nonempty (PairTest R B I)) →
      GapBound U 1 (c * area U) := by
  let b := m/B
  have hb : 0 < b := div_pos hm hB
  obtain ⟨C,hC,hc⟩ := hcut
  obtain ⟨δ,η,hδ,hδ',hη,hη',hloss⟩ := cutoff_choice hC (show 0 < b/4 by positivity)
  obtain ⟨M,hM,htr⟩ := hc δ η hδ hδ' hη hη'
  refine ⟨(b/4)/M, by positivity, ?_⟩
  intro U hUF hU ht
  apply unit_gap_of_exact
  intro n hn
  have hμ : Directions (surface d) := Or.inl rfl
  obtain ⟨R⟩ := S.compact hU hμ
  obtain ⟨l,hl,⟨P⟩⟩ := S.proj hU hn hμ
  obtain ⟨I,hI,⟨test⟩⟩ := ht R
  have htrace := T hU hμ R
  have hlow : b * area U ≤ ∑' i, |R.ev i| := by
    rw [show b = m/B from rfl, div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm _ B]
    exact hI.trans (test.duality htrace.summable)
  have hhigh := htrace.trace_bound P hM.le (htr U hUF R)
  have hsmall := mul_le_mul_of_nonneg_right hloss (area_nonneg U)
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  linarith only [hlow,hhigh,hsmall,mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) hM.le]

/-- Quantitative passage from the short-chord error to half the half-space term. -/
theorem pair_large {c C P R I : ℝ} (hc : 0 < c) (hP : 0 ≤ P) (hR : 0 < R)
    (hlarge : 2*C/c ≤ R) (herr : |I - c*P| ≤ C*P/R) : c/2 * P ≤ I := by
  have hb : C*P/R ≤ c/2 * P := by
    rw [div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlarge) hP]
  linarith only [(abs_le.mp herr).1, hb]

end Gap
