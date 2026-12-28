-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Synthesis
public import Gap.Slab

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open Laplacian
open scoped SchwartzMap ComplexConjugate

variable {d n : ℕ} {U : Set (Space d)} {μ : Measure (Space d)}

abbrev DirCoords (U : Set (Space d)) := Fin (closedCount U 1) → ℂ

/-- Form and projection data on a complex module with a Green identity
for smooth tests and a finite-dimensional subspace in L². -/
structure FormSpectrum (U : Set (Space d)) (n : ℕ) where
  E : Type
  [add : AddCommGroup E]
  [modC : Module ℂ E]
  B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ
  hermitian : B.IsSymm
  dir : DirCoords U →ₗ[ℂ] E
  through : ∀ a, 0 ≤ (B (dir a) (dir a)).re
  proj : E →ₗ[ℂ] (Fin n → ℂ)
  low : (Fin n → ℂ) →ₗ[ℂ] E
  proj_low : ∀ a, proj (low a) = a
  complement : ∀ x, proj x = 0 → (B x x).re ≤ 0
  orthogonal : ∀ x, proj x = 0 → ∀ y, B (low y) x = 0
  /-- Restriction of twice continuously differentiable functions. -/
  res : (Space d → ℂ) → E
  res_add : ∀ f g, ContDiff ℝ 2 f → ContDiff ℝ 2 g → res (f+g) = res f + res g
  res_smul : ∀ (a : ℂ) f, ContDiff ℝ 2 f → res (a • f) = a • res f
  form : ∀ f, ContDiff ℝ 2 f → B (res f) (res f) = (Waves.form U f : ℂ)
  /-- Bounded-domain Green identity for a zero-trace function in the second slot. -/
  ext : DirCoords U →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Space d))
  faithful : Function.Injective ext
  parts : ∀ a f, ContDiff ℝ 2 f → B (res f) (dir a) =
    ∫ x, conj ((Δ f) x + f x) * ext a x
  /-- The underlying L² realization of the low spectral subspace. -/
  S : Submodule ℂ (Waves.Mode U)
  [finite : FiniteDimensional ℂ S]
  rank : Module.finrank ℂ S = n
  embed : E →ₗ[ℂ] Waves.Mode U
  test_eq : ∀ f, ContDiff ℝ 2 f → ∀ h : MemLp f 2 (volume.restrict U),
    embed (res f) = h.toLp f
  low_energy : ∀ y, (B (low y) (low y)).re ≤ ‖embed (low y)‖^2
  intertwine : ∀ x, embed (low (proj x)) = (S.orthogonalProjectionOnto (embed x) : Waves.Mode U)

attribute [instance] FormSpectrum.add FormSpectrum.modC FormSpectrum.finite

namespace FormSpectrum

variable (S : FormSpectrum U n)

theorem projected_form (x : S.E) :
    (S.B x x).re ≤ ‖S.S.orthogonalProjectionOnto (S.embed x)‖^2 := by
  let y := S.low (S.proj x)
  have hk : S.proj (x-y) = 0 := by simp [y, S.proj_low]
  have h1 : S.B y (x-y) = 0 := S.orthogonal _ hk _
  have h2 : S.B (x-y) y = 0 := by rw [← S.hermitian.eq, h1]; simp
  have he := S.complement _ hk
  have hl := S.low_energy (S.proj x)
  rw [S.intertwine, Submodule.norm_coe] at hl
  have hx : S.B x x = S.B y y + S.B (x-y) (x-y) := by
    have ha : S.B (y + (x-y)) (y + (x-y)) = S.B y y + S.B (x-y) (x-y) := by
      rw [map_add S.B, LinearMap.add_apply, map_add, map_add, h1, h2, add_zero, zero_add]
    simpa using ha
  rw [hx, Complex.add_re]
  exact (add_le_of_nonpos_right he).trans hl

def lowModes : LowModes U n where
  S := S.S
  rank := S.rank
  projection := by
    intro hV p _
    have hc : ContDiff ℝ 2 (Waves.wave p) := by
      have he := (Complex.ofRealCLM.comp ((innerSL ℝ).flip p)).contDiff (n := (2 : ℕ∞ω))
      exact (he.mul (contDiff_const (c := Complex.I))).cexp
    have hb := S.projected_form (S.res (Waves.wave p))
    rw [S.form _ hc, Complex.ofReal_re, S.test_eq _ hc (Waves.wave_memLp hV p)] at hb
    exact hb

def waveMap [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) : Density μ →ₗ[ℂ] S.E where
  toFun f := S.res (synthesize μ f)
  map_add' f g := by rw [map_add, S.res_add _ _ (synth_smooth hμ f) (synth_smooth hμ g)]
  map_smul' a f := by rw [map_smul, S.res_smul _ _ (synth_smooth hμ f)]; rfl

theorem orth_wave [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (a : DirCoords U) (f : Density μ) : S.B (S.dir a) (S.waveMap hμ f) = 0 := by
  have he : S.B (S.waveMap hμ f) (S.dir a) = 0 := by
    change S.B (S.res (synthesize μ f)) (S.dir a) = 0
    rw [S.parts _ _ (synth_smooth hμ f)]
    have hzero (x) : Δ (synthesize μ f) x + synthesize μ f x = 0 :=
      congrFun (synth_helmholtz hμ f) x
    simp [hzero]
  rw [← S.hermitian.eq, he]; simp

def test (φ : 𝓢(Space d, ℂ)) := S.res (Complex.conjCLE ∘ (φ : Space d → ℂ))

theorem test_identity (a : DirCoords U) (φ : 𝓢(Space d, ℂ)) :
    S.B (S.test φ) (S.dir a) = Lp.toTemperedDistribution (S.ext a) (Δ φ + φ) := by
  have hc : ContDiff ℝ 2 (Complex.conjCLE ∘ (φ : Space d → ℂ)) :=
    Complex.conjCLE.contDiff.comp (φ.smooth _)
  rw [test, S.parts _ _ hc, Lp.toTemperedDistribution_apply,
    InnerProductSpace.laplacian_CLE_comp_left]
  apply integral_congr_ae
  filter_upwards with x
  simp [SchwartzMap.laplacian_apply, smul_eq_mul]

def projection (hU : Domain U) (hμ : Directions μ) : Projection U μ n :=
  let _ := hμ.finite
  let A := S.waveMap hμ.norm
  { FormDomain := S.E
    system := {
      B := S.B
      hermitian := S.hermitian
      dir := S.dir
      dir_nonneg := S.through
      K := (S.B.comp A).compl₂ A
      wave := A
      wave_energy := fun _ => rfl
      wave_orth := S.orth_wave hμ.norm
      proj := S.proj
      low := S.low
      proj_low := S.proj_low
      ker_nonpos := S.complement
      low_orth := S.orthogonal
      dim := d
      extend := S.ext
      extend_injective := S.faithful
      test := S.test
      extension_identity := S.test_identity }
    dim_eq := rfl
    volume_form := fun f => (S.form _ (synth_smooth hμ.norm f)).trans
      (synth_form hU.bounded hμ.norm f).symm }

end FormSpectrum

end Gap
