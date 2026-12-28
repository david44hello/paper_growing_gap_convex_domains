-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.PairAnalysis
public import Gap.Fixed

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {α : ℝ} {U : Set (Space d)}

/-- The boundary test with the profiles fixed before the choice of domain.
The patch count k controls its norm. -/
theorem test_pieces (hb : PatchBound d α) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ W : Boundary d, ∀ η : ℝ, ∀ P : W.Pieces (1/16) η k,
      ∀ U : Set (Space d), Domain U → ∀ R : Resolution U (surface d),
        Nonempty (PairTest R B (pairValue U W.N ((W.measure α).restrict P.kept))) := by
  obtain ⟨L,hL,h⟩ := test_constant d
  obtain ⟨M,hM,hbound⟩ := hb (by norm_num : (0:ℝ) < 1/16) (by norm_num) window₀ k
  refine ⟨L*M,mul_pos hL hM,?_⟩
  intro W η P U hU R
  obtain ⟨A,hA,hact⟩ := hbound W η P
  exact h U hU W _ A M hA hact R

theorem capture_convex (hd : 2 ≤ d) (hb : PatchBound d α)
    (hg : ConvexSurfaceInput d α) (D : DoublePhase d) (L : OneFlux d) :
    ChordPairing d := by
  obtain ⟨k,hk⟩ := Boundary.uniform_convex_pieces d (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨B,hB,ht⟩ := test_pieces hb k
  obtain ⟨C,hC,hdec⟩ := decay D
  have hconst := polarErrorConstant_nonneg d hC
  refine ⟨B,1 + polarErrorConstant d C,flux d,hB,by positivity,flux_pos hd,?_⟩
  intro U hu K R
  obtain ⟨W,hw⟩ := hg U hu
  obtain ⟨P,hcov⟩ := hk W hw.support 0
  have htest := ht W 0 P U hu.1 R
  rw [hcov, Measure.restrict_eq_self_of_ae_mem (W.carried α)] at htest
  refine ⟨_,?_,htest⟩
  have h := pairingKernel_polarError_le (C := C) hd hu.1.bounded hu.1.isOpen hu.2
    K.pos K.ball W.normal (ae_of_all _ W.unit) hw.planes hw.projection
    radial_cont window₀.smooth.continuous window₀.even
    (fun n hn z => (hdec n hn z).1) (fun n hn z => (hdec n hn z).2) (all_flux L)
  rw [hw.area_eq] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ K.pos.le)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (area_nonneg U)

theorem kept_half {W : Boundary d} {k : ℕ} (P : W.Pieces (1/16) (1/2) k)
    (h : Represents U α W) :
    area U / 2 ≤ ((W.measure α).restrict P.kept).real univ := by
  have he := (P.discard α)
  have hreal := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
  have hadd := measureReal_add_measureReal_compl (μ := W.measure α) P.measurable_kept
  rw [← h.area_eq]
  simp only [Measure.real_def, Measure.restrict_apply_univ] at *
  linarith

theorem capture_fixed (hd : 2 ≤ d) (hb : PatchBound d α)
    (hU : Domain U) (hg : FixedSurfaceInput U α) (D : DoublePhase d) (L : OneFlux d) :
    FixedPairing U := by
  obtain ⟨W,hDG,hw,_⟩ := hg
  obtain ⟨k,⟨P⟩⟩ := W.fixed_pieces hU hDG (by norm_num : (0:ℝ) < 1/16)
    (by norm_num) (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨B,hB,ht⟩ := test_pieces hb k
  obtain ⟨g,hg,hbound⟩ := envelope D
  let σ := (W.measure α).restrict P.kept
  let I := fun r : ℝ => ∫ x, (∫ z, scalar (W.N x) z *
    U.indicator (fun _ => (1:ℝ)) (x - r⁻¹ • z)) ∂σ
  have hT : ∀ᵐ x ∂σ, Tendsto (FixedPatch.indicatorError U x (W.N x)) atTop (𝓝 0) :=
    ae_restrict_of_ae (Measure.ae_smul_measure hDG (ENNReal.ofReal α))
  refine ⟨B,flux d,σ.real univ,I,hB,flux_pos hd,kept_half P hw,?_,?_⟩
  · exact LocalPair.tendsto_pairing (σ := σ) hU.isOpen.measurableSet W.normal
      (ae_of_all _ W.unit) radial_cont window₀.smooth.continuous hg hbound hT
      (fun n hn => (all_flux L n hn).symm)
  intro r hr R
  have htest := ht (W.scaled r hr) _ (P.scaled hr) _ (hU.dilate hr) R
  have he : (P.scaled hr).kept = r • P.kept := by
    simp only [Boundary.Pieces.kept, Boundary.Pieces.scaled, smul_set_iUnion]
  rw [he, W.scaled_piece hr α P.measurable_kept P.subset] at htest
  have hid := LocalPair.pairing_dilate U W.N σ radial window₀.b hr
  change pairValue (dilate r U) (W.scaled r hr).N
    (ENNReal.ofReal (r^(d-1)) • σ.map (fun x => r • x)) = r^(d-1) * I r at hid
  rw [mul_comm (I r), ← hid]
  exact htest

end Gap
