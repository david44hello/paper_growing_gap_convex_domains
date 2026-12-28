-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.PairAnalysis

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {U : Set (Space d)} {W : Boundary d} {α r : ℝ}

theorem transform_dilate (hr : 0 < r) (U : Set (Space d)) (z : Space d) :
    indicatorTransform (dilate r U) z = (r:ℂ)^d * indicatorTransform U (r • z) := by
  let f := fun y => Complex.exp ((⟪z,y⟫:ℂ) * Complex.I)
  have hh : (∫ x in U, f (r • x)) =
      ((r:ℂ)^d)⁻¹ * indicatorTransform (dilate r U) z := by
    simpa only [Space,finrank_euclideanSpace_fin,Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_pow] using!
      Measure.setIntegral_comp_smul_of_pos volume f U hr
  have he : indicatorTransform U (r • z) = ∫ x in U, f (r • x) := by
    simp only [indicatorTransform,f,real_inner_smul_left,real_inner_smul_right]
  rw [he,hh,mul_inv_cancel_left₀ (pow_ne_zero _ (by exact_mod_cast hr.ne'))]

theorem Boundary.scaled_measure (W : Boundary d) (hr : 0 < r) (α : ℝ) :
    (W.scaled r hr).measure α = ENNReal.ofReal (r^(d-1)) •
      (W.measure α).map (fun x => r • x) := by
  have h := W.scaled_piece hr α W.measurable (Set.Subset.refl _)
  have hm : ∀ᵐ x ∂(W.scaled r hr).measure α, x ∈ r • W.B := (W.scaled r hr).carried α
  rw [Measure.restrict_eq_self_of_ae_mem hm,
    Measure.restrict_eq_self_of_ae_mem (W.carried α)] at h
  exact h

theorem Represents.dilate (h : Represents U α W) (hd : 2 ≤ d) (hr : 0 < r) :
    Represents (Gap.dilate r U) α (W.scaled r hr) where
  area_eq := by
    have hm : Measurable (fun x : Space d => r • x) := measurable_id.const_smul r
    rw [area_dilate hd hr, ← h.area_eq, W.scaled_measure hr α]
    simp only [Measure.real_def,smul_apply,Measure.map_apply hm MeasurableSet.univ,
      preimage_univ,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    exact mul_comm _ _
  gauss := by
    intro z
    let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
    rw [W.scaled_measure hr α, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
      Complex.real_smul, Complex.ofReal_pow, transform_dilate hr]
    have hm : (fun x : Space d => r • x) = ⇑e := rfl
    rw [hm,integral_map_equiv]
    have hs : ∀ x, (W.scaled r hr).N (e x) = W.N x := fun x => by
      change W.N (r⁻¹ • r • x) = W.N x
      rw [inv_smul_smul₀ hr.ne']
    have hz (x : Space d) : ⟪z,e x⟫ = ⟪r • z,x⟫ := by
      change ⟪z,r • x⟫ = _
      rw [real_inner_smul_left,real_inner_smul_right]
    simp_rw [hs,hz]
    have hgg := h.gauss (r • z)
    simp only [real_inner_smul_left,Complex.ofReal_mul,mul_assoc, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr] at hgg
    rw [integral_const_mul] at hgg
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    apply mul_left_cancel₀ hr'
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ d by omega)]
    have hh := congrArg (fun a => (r:ℂ)^(d-1) * a) hgg
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)] at hh
    simp only [real_inner_smul_left, Complex.ofReal_mul, mul_assoc]
    rw [hh,show (r:ℂ)^d = (r:ℂ)^(d-1)*r from (by rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ d by omega)])]
    ring

theorem fixed_surface_of_tangent (hd : 2 ≤ d)
    (h : Represents U α W) (ht : W.Tangent U) : FixedSurfaceInput U α :=
  ⟨W,ht,h,fun _ hr => h.dilate hd hr⟩

end Gap
