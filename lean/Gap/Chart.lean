-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CapNorm
public import Gap.CapGeometry
public import Gap.Trace

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open PlaneWave
variable {d m : ℕ} {U : Set (Space d)} {τ H : ℝ} {v : Space d}

abbrev Cylinder (m : ℕ) := Space m × ℝ

/-- Graph data satisfying the sphere, margin and phase identities.
In the geometric construction the phase offset comes from a translation. -/
structure Hemisphere (ρ : Cylinder m → Space d) (τ : ℝ) where
  D : Set (Space m)
  h : Space m → ℝ
  dir : Space m → Space d
  offset : Space m → ℝ
  domain : MeasurableSet D
  height : Measurable h
  direction : Measurable dir
  measurable : Measurable offset
  sphere : ∀ y ∈ D, ‖y‖^2 + h y ^ 2 = 1
  margin : ∀ y ∈ D, τ/4 ≤ |h y|
  coords : ∀ y ∈ D, ∀ z, ⟪dir y, -(ρ z)⟫ = ⟪z.1,y⟫ + z.2 * h y + offset y

namespace Hemisphere

variable {ρ : Cylinder m → Space d} (J : Hemisphere ρ τ)

def weight (y : Space m) : ℝ := 1 / |J.h y|
def ν := capMeasure J.D J.weight
def σ := J.ν.map J.dir

def pull (g : Space d → ℂ) (y : Space m) : ℂ :=
  Complex.exp ((J.offset y : ℂ) * Complex.I) * g (J.dir y)

theorem chart (ht : 0 < τ) : CapChart J.D J.h J.weight (4/τ) :=
  CapChart.of_hemisphere ht J.domain J.height J.sphere J.margin

theorem pull_mem {g : Space d → ℂ} (hg : MemLp g 2 J.σ) : MemLp (J.pull g) 2 J.ν := by
  have hi : MemLp (g ∘ J.dir) 2 J.ν := hg.comp_of_map J.direction.aemeasurable
  have hp : Measurable (fun y => Complex.exp ((J.offset y : ℂ) * Complex.I)) :=
    (J.measurable.complex_ofReal.mul_const _).cexp
  refine hi.of_le (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => by simp [pull, Complex.norm_exp_ofReal_mul_I]

theorem pull_energy {g : Space d → ℂ} (hg : MemLp g 2 J.σ) :
    (∫ y, ‖J.pull g y‖^2 ∂J.ν) = ∫ p, ‖g p‖^2 ∂J.σ := by
  rw [σ, integral_map (f := fun p => ‖g p‖^2) J.direction.aemeasurable (hg.aestronglyMeasurable.norm.pow 2)]
  simp [pull, Complex.norm_exp_ofReal_mul_I]

/-- Extension written in the local chart, without differentiating its input. -/
theorem pull_wave (ht : 0 < τ) {g : Space d → ℂ} (hg : MemLp g 2 J.σ)
    (z : Cylinder m) :
    (∫ p, g p * a (-(ρ z)) p ∂J.σ) =
    capExtension J.D J.h J.weight (J.pull g) z.1 z.2 := by
  have hmeas := hg.aestronglyMeasurable.mul (continuous_a (-(ρ z))).aestronglyMeasurable
  rw [σ, integral_map (f := fun p => g p * a (-ρ z) p) J.direction.aemeasurable hmeas]
  unfold ν capMeasure capExtension
  rw [integral_withDensity_eq_integral_toReal_smul (J.chart ht).weight.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem J.domain] with y hy
  rw [ENNReal.toReal_ofReal ((J.chart ht).bounds y hy).1, Complex.real_smul]
  simp only [a, J.coords y hy z, Complex.ofReal_add, add_mul, Complex.exp_add,
    capPhase, pull]
  ring

theorem wave_bound (ht : 0 < τ) (hH : 0 < H) {g : Space d → ℂ} (hg : MemLp g 2 J.σ) :
    CapSlabBound (fun z => ∫ p, g p * a (-(ρ z)) p ∂J.σ) H
      (H * (2 * Real.pi)^m * (4/τ) * ∫ p, ‖g p‖^2 ∂J.σ) := by
  simp_rw [J.pull_wave ht hg, ← J.pull_energy hg]
  exact (J.chart ht).surface_bound (J.pull_mem hg) hH.le
end Hemisphere

/-- Two hemisphere charts splitting the cap measure, with a measurable map
pushing volume on a subset of the cylinder with heights in `(0,H+2)` to volume on `U`. -/
structure Charts (U : Set (Space d)) (v : Space d) (τ H : ℝ) where
  ρ : Cylinder (d-1) → Space d
  meas : Measurable ρ
  V : Set (Cylinder (d-1))
  slab : V ⊆ univ ×ˢ Ioo 0 (H+2)
  position : (volume.restrict V).map ρ = volume.restrict U
  north : Hemisphere ρ τ
  south : Hemisphere ρ τ
  freq : caps v τ = north.σ + south.σ

def ChartInput (d : ℕ) : Prop :=
  ∀ (U : Set (Space d)) (v : Space d) (a H τ : ℝ), Domain U → ‖v‖ = 1 →
    0 < H → 0 < τ → τ < 1/4 → (∀ x ∈ U, a ≤ ⟪v,x⟫ ∧ ⟪v,x⟫ ≤ a + H) →
    Nonempty (Charts U v τ H)

def chartBound (d : ℕ) (H τ : ℝ) : ℝ :=
  2 * ((H+2) * (2 * Real.pi)^(d-1) * (4/τ))

theorem Charts.estimate (J : Charts U v τ H) (ht : 0 < τ) (hH : 0 < H)
    {g : Space d → ℂ} (hg : MemLp g 2 (caps v τ))
    {F : Space d → ℂ} (hf : Continuous F)
    (heq : ∀ x, F x = ∫ p, g p * a (-x) p ∂caps v τ) :
    (∫ x in U, ‖F x‖^2) ≤ chartBound d H τ * ∫ p, ‖g p‖^2 ∂caps v τ := by
  have h1 : J.north.σ ≤ caps v τ := by rw [J.freq]; exact Measure.le_add_right le_rfl
  have h2 : J.south.σ ≤ caps v τ := by rw [J.freq]; exact Measure.le_add_left le_rfl
  have hi := hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hi₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hsum (x) : F x = (∫ p, g p * a (-x) p ∂J.north.σ) +
      ∫ p, g p * a (-x) p ∂J.south.σ := by
    have hi' : Integrable (fun p => g p * a (-x) p) (caps v τ) := by
      refine hi.norm.mono' (hg.aestronglyMeasurable.mul
        (continuous_a (-x)).aestronglyMeasurable) ?_
      exact ae_of_all _ fun p => by simp
    rw [heq x, J.freq, integral_add_measure (hi'.mono_measure h1) (hi'.mono_measure h2)]
  have hH' : 0 < H+2 := by linarith
  have h := ((J.north.wave_bound ht hH' (hg.mono_measure h1)).add
    (J.south.wave_bound ht hH' (hg.mono_measure h2))).on_subset J.slab
  rw [← J.position, integral_map (f := fun x => ‖F x‖^2) J.meas.aemeasurable (hf.norm.pow 2).aestronglyMeasurable]
  simp_rw [hsum]
  refine h.2.trans_eq ?_
  rw [J.freq, integral_add_measure (hi₂.mono_measure h1) (hi₂.mono_measure h2)]
  unfold chartBound
  ring

end Gap
