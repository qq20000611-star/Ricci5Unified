import Ricci5.KummerB4Representative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Uniqueness of a continuous distributional expression in a material chart -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] {Ω : Set Y} {f g : Y → ℝ}

theorem Test.separates (u : IsOpen Ω) (s : Continuous f) (t : Continuous g)
    (e : ∀ T : Test Ω, T.read μ f = T.read μ g) : EqOn f g Ω := by
  have w : ∀ᵐ x ∂μ, x ∈ Ω → (f-g) x = 0 := by
    apply u.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((s.sub t).locallyIntegrable.locallyIntegrableOn Ω)
    intro φ v k h
    let T : Test Ω := ⟨φ,v.of_le (by simp),k,h⟩
    have eq : T.read μ f - T.read μ g = 0 := sub_eq_zero.mpr (e T)
    rw [←eq]
    simp only [Test.read]
    rw [←integral_sub (T.integrable s) (T.integrable t)]
    congr 1
    ext x
    change φ x * (f x-g x) = f x*φ x-g x*φ x
    ring
  have h : f =ᵐ[μ.restrict Ω] g :=
    (ae_restrict_iff' u.measurableSet).mpr <|
      w.mono fun x h hx => sub_eq_zero.mp (h hx)
  exact Measure.eqOn_of_ae_eq h s.continuousOn t.continuousOn (by rw [u.interior_eq]; exact subset_closure)

theorem Identity.unique {d : ι → Y} {flux : ι → Y → ℝ}
    (u : IsOpen Ω) (s : Continuous f) (t : Continuous g)
    (h : Identity μ Ω d f flux) (k : Identity μ Ω d g flux) : EqOn f g Ω :=
  Test.separates u s t fun T => (h T).trans (k T).symm

end Weak

end Ricci5.Kummer.Residual
