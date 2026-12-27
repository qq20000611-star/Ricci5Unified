import Ricci5.KummerB3Forcing

/-! # Central volume, fixed shells and axial difference quotients -/
noncomputable section
open Set Real Filter MeasureTheory
namespace Ricci5.Kummer.Projection

def Zone.fibre {Ω : Type*} (z : Zone Ω) (X : Type*) : Zone (Ω × X) where
  link i j := z.link i.1 j.1 ∧ i.2 = j.2
  d i j := z.d i.1 j.1
  refl _ := ⟨z.refl _,rfl⟩
  nn _ _ h := z.nn _ _ h.1

/-- Ω indexes samples, each attached to its own comparison centre.
cμ and w are evaluated at the centre, μ at the actual sample. -/
structure Central (Ω X : Type*) [MeasurableSpace X] where
  z : Zone Ω
  w : Ω → Scales
  s : Ω → X → ℝ
  μ : Ω → Measure X
  cμ : Ω → Measure X
  ρ : Ω → X → ℝ
  σ : ℝ
  C : ℝ
  positive : 0 < σ
  nn : 0 ≤ C
  common : ∀ i, (w i).σ = σ
  finite : ∀ i, IsFiniteMeasure (cμ i)
  shells : ∀ i, Shells (cμ i) (s i) (w i).a C
  ref : ∀ i j, z.link i j → cμ i = cμ j
  nonneg : ∀ i x, 0 ≤ ρ i x
  measurable : ∀ i, Measurable (ρ i)
  volume : ∀ i, μ i = (cμ i).withDensity (fun x => ENNReal.ofReal (ρ i x))
  density : Big (z.fibre X) 1 (fun ix => ρ ix.1 ix.2)

namespace Central
variable {Ω X : Type*} [MeasurableSpace X] (a : Central Ω X)

def domain : ScaleDomain (Ω × X) where
  z := a.z.fibre X
  s ix := a.s ix.1 ix.2
  w ix := a.w ix.1
  range ix := (a.shells ix.1).range _

def rhs (i : Ω) := (a.w i).rhs
def base (i : Ω) := (a.w i).baseline
def rate (i : Ω) := (a.w i).a^2/(a.w i).L
theorem rhs_nn (i) : 0 ≤ a.rhs i := (a.w i).rhs_nn
theorem base_le (i) : a.base i ≤ a.rhs i := (a.w i).baseline_le
theorem rate_nn (i) : 0 ≤ a.rate i := div_nonneg (sq_nonneg _) (a.w i).Lpos.le
theorem rate_square (i) : (a.rate i)^2 = a.base i := by
  unfold rate base Scales.baseline
  ring

theorem volume_integral (f : X → ℝ) (i) :
    (∫ x, f x ∂a.μ i) = (∫ x, a.ρ i x*f x ∂a.cμ i) := by
  rw [a.volume i,integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (a.ρ i x))
    (ENNReal.measurable_ofReal.comp (a.measurable i))
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [ENNReal.toReal_ofReal (a.nonneg i _),smul_eq_mul]

theorem volume_int (f : X → ℝ) (i) (h : Integrable f (a.μ i)) :
    Integrable (fun x => a.ρ i x*f x) (a.cμ i) := by
  rw [a.volume i] at h
  have t := (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (a.measurable i))
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp h
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (a.nonneg i _),smul_eq_mul] using t

def factor (K : ℝ) := 2*K*a.C*shellConstant (min 1 a.σ)

theorem shell (i : Ω) {f : X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, |f x| ≤ K*a.domain.cost (i,x)) :
    |∫ x, f x ∂a.cμ i| ≤ a.factor K * a.rhs i := by
  let := a.finite i
  have H := (a.w i).integrate_cost (a.shells i) hK h
  rwa [Scales.δ,a.common i] at H

theorem integrate {f : Ω → X → ℝ}
    (hi : ∀ i, Integrable (f i) (a.μ i))
    (h : Big a.domain.z a.domain.cost (fun ix => f ix.1 ix.2)) :
    Big a.z a.rhs (fun i => ∫ x, f i x ∂a.μ i) := by
  obtain ⟨K,k⟩ := a.density.left h
  let L := max 1 (a.factor K)
  have k0 := k.nonneg
  have e (i) := mul_le_mul_of_nonneg_right (le_max_right 1 (a.factor K)) (a.rhs_nn i)
  refine ⟨L,le_max_left _ _,?_,?_,?_⟩
  · intro i
    rw [a.volume_integral]
    exact (a.shell i k0 fun x => k.value (i,x)).trans (e i)
  · intro i j link
    rw [a.volume_integral,← a.ref i j link]
    exact (a.shell i k0 fun x => k.other (i,x) (j,x) ⟨link,rfl⟩).trans (e i)
  · intro i j link
    have dj := a.volume_int _ _ (hi j)
    rw [← a.ref _ _ link] at dj
    rw [a.volume_integral,a.volume_integral _ j,← a.ref _ _ link,
      ← integral_sub (a.volume_int _ _ (hi i)) dj]
    have hd := a.z.nn _ _ link
    apply le_trans _ (mul_le_mul_of_nonneg_right (e i) hd)
    rw [show a.factor K*a.rhs i*a.z.d i j = a.factor (K*a.z.d i j)*a.rhs i by
      unfold factor; ring]
    apply a.shell i (mul_nonneg k0 hd)
    intro x
    rw [mul_right_comm K (a.z.d i j)]
    exact k.osc (i,x) (j,x) ⟨link,rfl⟩

open Tensor
theorem forcing {u : Ω → X → Point} {Z : Ω → X → Test}
    (h : Data a.domain (fun ix => u ix.1 ix.2))
    (k : TestBound a.domain (fun ix => Z ix.1 ix.2))
    (hi : ∀ i, Integrable (fun x => forcingDensity (u i x) (Z i x)) (a.μ i)) :
    ∃ ε > 0, (∀ x, a.domain.H x ≤ ε) →
      Big a.z a.rhs (fun i => ∫ x, forcingDensity (u i x) (Z i x) ∂a.μ i) := by
  obtain ⟨ε,he,r⟩ := h.controlled k
  exact ⟨ε,he,fun t => a.integrate hi (r t)⟩

end Central
end Ricci5.Kummer.Projection
