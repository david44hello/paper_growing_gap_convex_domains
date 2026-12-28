-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.RealCast
public import Gap.GraphSmooth
public import Gap.GraphDirIBP
public import Gap.Forms

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open Laplacian
open scoped ComplexConjugate
namespace Graph

variable {d : ℕ} {U : Set (Space d)}

def compactCore (U : Set (Space d)) : Submodule ℂ (H U) where
  carrier := core U
  zero_mem' := by
    refine ⟨0,contDiff_const,HasCompactSupport.zero,by simp,?_,?_⟩
    · exact Lp.coeFn_zero ℂ 2 _
    · intro i
      change ∀ᵐ p ∂volume.restrict U, (0 : Mode U) p = fderiv ℝ (fun _ : Space d => (0:ℂ)) p _
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict U)] with p hp
      rw [hp, (hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) p).fderiv]
      rfl
  add_mem' := by
    rintro x y ⟨f,hf,hfc,hfu,hfx⟩ ⟨g,hg,hgc,hgu,hgy⟩
    exact ⟨f+g,hf.add hg,hfc.add hgc,(tsupport_add _ _).trans (union_subset hfu hgu),
      hfx.add hgy (hf.differentiable (by simp)) (hg.differentiable (by simp))⟩
  smul_mem' := by
    rintro c x ⟨f,hf,hfc,hfu,hfx⟩
    exact ⟨c • f,contDiff_const.smul hf,hfc.smul_left,
      (tsupport_smul_subset_right (fun _ => c) _).trans hfu,
      hfx.smul c (hf.differentiable (by simp))⟩

theorem extend_mem (ho : MeasurableSet U) (f : Mode U) :
    MemLp (U.indicator (⇑f)) 2 volume :=
  (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr (Lp.memLp f)

def extend (ho : MeasurableSet U) : Mode U →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Space d)) where
  toFun f := (extend_mem ho f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (extend_mem ho (f+g)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    have h := (ae_eq_restrict_iff_indicator_ae_eq ho).mp (Lp.coeFn_add f g)
    refine h.trans ?_
    filter_upwards [(extend_mem ho f).coeFn_toLp,(extend_mem ho g).coeFn_toLp] with p hp hq
    simp [hp,hq,indicator_add']
  map_smul' c f := by
    apply Lp.ext
    refine (extend_mem ho (c • f)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    have h := (ae_eq_restrict_iff_indicator_ae_eq ho).mp (Lp.coeFn_smul c f)
    refine h.trans ?_
    filter_upwards [(extend_mem ho f).coeFn_toLp] with p hp
    by_cases hx : p ∈ U <;> simp [hx,hp]

theorem extend_inj (ho : MeasurableSet U) : Function.Injective (extend ho) := by
  intro f g h
  apply Lp.ext
  apply (ae_eq_restrict_iff_indicator_ae_eq ho).mpr
  have he : (extend_mem ho f).toLp _ = (extend_mem ho g).toLp _ := h
  exact (extend_mem ho f).coeFn_toLp.symm.trans (he ▸ (extend_mem ho g).coeFn_toLp)

theorem energy_extend (hU : Domain U) (f : Space d → ℂ) (hf : ContDiff ℝ 2 f)
    (y : H U) (hy : y ∈ (compactCore U).topologicalClosure) :
    energy (res hU f) y =
      ∫ p, conj ((Δ f) p + f p) * extend hU.isOpen.measurableSet (J U y) p := by
  rw [energy_eq_integral_of_mem_closure_core hU f hf _ (res_jet hU hf) y hy]
  rw [← integral_indicator hU.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [(extend_mem hU.isOpen.measurableSet (J U y)).coeFn_toLp] with p hp
  change _ = conj ((Δ f) p + f p) * (extend_mem hU.isOpen.measurableSet (J U y)).toLp _ p
  rw [hp]
  by_cases hx : p ∈ U <;> simp [hx]

def combine {m : ℕ} (u : Fin m → H U) : (Fin m → ℂ) →ₗ[ℂ] H U where
  toFun a := ∑ i, a i • u i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul,Finset.smul_sum]

theorem combine_mem {m : ℕ} {u : Fin m → H U} (hu : ∀ i, u i ∈ closure (core U))
    (a : Fin m → ℂ) : combine u a ∈ (compactCore U).topologicalClosure := by
  change (∑ i, a i • u i) ∈ (compactCore U).topologicalClosure
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (a i) (show u i ∈
    (compactCore U).topologicalClosure from hu i)

theorem combine_injective {m : ℕ} {u : Fin m → H U} (ho : Orthonormal ℂ (fun i => J U (u i))) :
    Function.Injective ((J U).toLinearMap.comp (combine u)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have hz : ∑ i, a i • J U (u i) = 0 := by simpa [combine, map_sum] using ha
  exact funext (Fintype.linearIndependent_iff.mp ho.linearIndependent a hz)

theorem combine_nonneg {m : ℕ} {u : Fin m → H U} {e : Fin m → ℝ}
    (hdiag : ∀ i j, energy (u i) (u j) = if i = j then (e i : ℂ) else 0)
    (he : ∀ i, 0 ≤ e i) (a : Fin m → ℂ) :
    0 ≤ (B U (combine u a) (combine u a)).re := by
  have h : B U (combine u a) (combine u a) =
      ∑ i, ((e i : ℂ) * (a i * conj (a i))) := by
    change B U (∑ i, a i • u i) (∑ j, a j • u j) = _
    rw [map_sum (B U),LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,Finset.sum_eq_single i]
    · rw [map_smulₛₗ (B U), LinearMap.smul_apply, map_smul, B_apply, hdiag, ite_eq_left rfl]
      change conj (a i) * (a i * (e i : ℂ)) = _
      ring
    · intro j _ hji
      rw [map_smulₛₗ (B U), LinearMap.smul_apply, map_smul,B_apply,hdiag,ite_eq_right (Ne.symm hji)]
      simp
    · simp
  rw [h,Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (he i) (Complex.normSq_nonneg _)

end Graph
end Gap
