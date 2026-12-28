-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.GraphBase
public import Gap.Waves

/-!
# Smooth restrictions to the graph space

Version 1.0. Boundedness gives square integrability of each continuous coordinate.
The graph records the value and each coordinate of the real Fréchet derivative
as separate complex L² classes.
Their almost-everywhere descriptions determine the entire jet and its shifted energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace Gap
namespace Graph

variable {d : ℕ} {U : Set (Space d)} {f g : Space d → ℂ} {z w : Ambient U}

private theorem memLp_of_continuous (hU : Bornology.IsBounded U) (hf : Continuous f) :
    MemLp f 2 (volume.restrict U) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact hU.isCompact_closure).mono_set
    subset_closure

/-- A global C² function gives a generator of the graph submodule. Only boundedness
of the set is needed to construct its value and derivative coordinates. -/
theorem exists_jet (hU : Bornology.IsBounded U) (hf : ContDiff ℝ 2 f) :
    ∃ x : H U, Jet U f x.val := by
  let D (i : Fin d) (p : Space d) := fderiv ℝ f p (EuclideanSpace.single i 1)
  have hv := memLp_of_continuous hU hf.continuous
  have hd (i) : MemLp (D i) 2 (volume.restrict U) :=
    memLp_of_continuous hU ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  let a : Ambient U := WithLp.toLp 2
    (hv.toLp f, WithLp.toLp 2 fun i => (hd i).toLp (D i))
  have ha : Jet U f a := ⟨hv.coeFn_toLp, fun i => (hd i).coeFn_toLp⟩
  have hs : a ∈ smoothJets U := ⟨f, hf, ha⟩
  exact ⟨⟨a, (Submodule.span ℂ (smoothJets U)).le_topologicalClosure
    (Submodule.subset_span hs)⟩, ha⟩

/-- Restriction on global C² functions, extended by zero outside that class. -/
def res (hU : Domain U) (f : Space d → ℂ) : H U := by
  classical
  exact if hf : ContDiff ℝ 2 f then (exists_jet hU.bounded hf).choose else 0

theorem res_of_not_contDiff (hU : Domain U) (hf : ¬ ContDiff ℝ 2 f) : res hU f = 0 := by
  rw [res, dite_eq_right hf]

theorem res_jet (hU : Domain U) {f : Space d → ℂ} (hf : ContDiff ℝ 2 f) :
    Jet U f (res hU f).val := by
  rw [res, dite_eq_left hf]
  exact (exists_jet hU.bounded hf).choose_spec

/-- The L² realization agrees with the class from any supplied membership proof. -/
theorem res_value (hU : Domain U) (f : Space d → ℂ) (hf : ContDiff ℝ 2 f)
    (hm : MemLp f 2 (volume.restrict U)) : J U (res hU f) = hm.toLp f := by
  apply Lp.ext
  filter_upwards [(res_jet hU hf).value, hm.coeFn_toLp] with x hx hy using hx.trans hy.symm

/-- Uniqueness uses equality of all L² coordinates, with a separate null set
allowed for each derivative. -/
theorem Jet.unique (hz : Jet U f z) (hw : Jet U f w) : z = w := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (Lp.ext ?_) (PiLp.ext fun i => Lp.ext ?_)
  · filter_upwards [hz.value, hw.value] with x hx hy using hx.trans hy.symm
  · filter_upwards [hz.deriv i, hw.deriv i] with x hx hy using hx.trans hy.symm

/-- Differentiability gives the addition rule for the derivatives. The two
jets already supply their L² representatives. -/
theorem Jet.add (hz : Jet U f z) (hw : Jet U g w)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) : Jet U (f + g) (z + w) := by
  constructor
  · refine (Lp.coeFn_add (val z) (val w)).trans ?_
    filter_upwards [hz.value, hw.value] with x hx hy
    simp only [Pi.add_apply, hx, hy]
  · intro i
    refine (Lp.coeFn_add (grad z i) (grad w i)).trans ?_
    filter_upwards [hz.deriv i, hw.deriv i] with x hx hy
    rw [Pi.add_apply, hx, hy, fderiv_add (hf x) (hg x)]
    rfl

/-- Constant complex scalars commute with real differentiation, including at zero. -/
theorem Jet.smul (hz : Jet U f z) (a : ℂ) (hf : Differentiable ℝ f) :
    Jet U (a • f) (a • z) := by
  constructor
  · refine (Lp.coeFn_smul a (val z)).trans ?_
    filter_upwards [hz.value] with x hx
    simp only [Pi.smul_apply, hx]
  · intro i
    refine (Lp.coeFn_smul a (grad z i)).trans ?_
    filter_upwards [hz.deriv i] with x hx
    rw [Pi.smul_apply, hx, fderiv_const_smul (hf x) a]
    rfl

theorem res_add (hU : Domain U) (f g : Space d → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    res hU (f + g) = res hU f + res hU g := by
  apply Subtype.ext
  exact (res_jet hU (f := f + g) (hf.add hg)).unique
    ((res_jet hU hf).add (res_jet hU hg) (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)))

theorem res_smul (hU : Domain U) (a : ℂ) (f : Space d → ℂ) (hf : ContDiff ℝ 2 f) :
    res hU (a • f) = a • res hU f := by
  apply Subtype.ext
  exact (res_jet hU (f := a • f) (hf.const_smul a)).unique
    ((res_jet hU hf).smul a (hf.differentiable (by norm_num)))

private theorem mode_self (u : Mode U) (h : ∀ᵐ x ∂volume.restrict U, u x = f x) :
    Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict U) ∧
      inner ℂ u u = ((∫ x in U, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have hm : MemLp f 2 (volume.restrict U) := MemLp.ae_eq h (Lp.memLp u)
  refine ⟨hm.norm.integrable_sq, ?_⟩
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- The graph inner product counts both mass and gradient. Subtracting it from
twice the mass leaves exactly the shifted form in the plane-wave argument.
The jet itself supplies all integrability needed to split the integral. -/
theorem Jet.energy_eq_form {x : H U} (hx : Jet U f x.val) :
    energy x x = (Waves.form U f : ℂ) := by
  let D (i : Fin d) (p : Space d) := fderiv ℝ f p (EuclideanSpace.single i 1)
  obtain ⟨hv, ev⟩ := mode_self (J U x) (f := f) hx.value
  have hd (i : Fin d) := mode_self (grad x.val i) (f := D i) (hx.deriv i)
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun p => ‖D i p‖ ^ 2) (volume.restrict U) := (hd i).1
  have hinner : inner ℂ x x = inner ℂ (J U x) (J U x) +
      ∑ i, inner ℂ (grad x.val i) (grad x.val i) := rfl
  rw [energy, hinner, ev, Waves.form, integral_sub hv (integrable_finsetSum _ hi),
    integral_finsetSum _ hi, Complex.ofReal_sub, Complex.ofReal_sum]
  simp_rw [fun i => (hd i).2]
  ring

theorem res_form (hU : Domain U) (f : Space d → ℂ) (hf : ContDiff ℝ 2 f) :
    energy (res hU f) (res hU f) = (Waves.form U f : ℂ) :=
  (res_jet hU hf).energy_eq_form

end Graph
end Gap
