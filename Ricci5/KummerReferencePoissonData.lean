import Ricci5.KummerDeterminantSource
import Ricci5.KummerGlobalVolume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The forcing constant for the determinant equation with the cut-off
Kummer volume density is the cohomological volume computed on all sixteen
caps. Both integrals use the actual pushforward of Haar measure. -/
noncomputable section
open MeasureTheory
namespace Ricci5.Kummer.RealGeometry

theorem integral_referenceVolume (P : BackgroundScale) (f : Resolved → ℝ) :
    (∫ y, f y ∂P.referenceVolume) = ∫ y, P.relativeDensity y*f y ∂CapVolume.flatMeasure := by
  have hm : Measurable (fun y : Resolved => ENNReal.ofReal (P.relativeDensity y)) :=
    ENNReal.continuous_ofReal.measurable.comp P.measurable_relativeDensity
  calc
    _ = ∫ y, (ENNReal.ofReal (P.relativeDensity y)).toReal • f y ∂CapVolume.flatMeasure :=
      integral_withDensity_eq_integral_toReal_smul (μ:=CapVolume.flatMeasure) hm
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [ENNReal.toReal_ofReal (P.relativeDensity_positive y).le,smul_eq_mul]

theorem integral_one_referenceVolume (P : BackgroundScale) :
    (∫ _ : Resolved, (1:ℝ) ∂P.referenceVolume) = CapVolume.mean P := by
  simpa only [integral_referenceVolume,mul_one] using CapVolume.integral_density P

theorem integral_reciprocal_referenceVolume (P : BackgroundScale) :
    (∫ y, (P.relativeDensity y)⁻¹ ∂P.referenceVolume) = 1 := by
  rw [integral_referenceVolume]
  simp [mul_inv_cancel₀ (P.relativeDensity_positive _).ne']

theorem massConstant_referenceVolume (P : BackgroundScale) :
    massConstant P P.referenceVolume = CapVolume.mean P := by
  rw [massConstant,integral_one_referenceVolume,integral_reciprocal_referenceVolume,div_one]

theorem determinantSource_referenceVolume (P : BackgroundScale) (y : Resolved) :
    determinantSource P P.referenceVolume y = 4*(CapVolume.mean P/P.relativeDensity y-1) := by
  rw [determinantSource,massConstant_referenceVolume,div_eq_mul_inv]

end Ricci5.Kummer.RealGeometry
