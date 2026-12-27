import Ricci5.KummerSchauderEquation
import Ricci5.KummerAnnularLift
import Ricci5.KummerCutRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Identification of the actual rescaled matrix at a cone center.
The two scalar parameters use the original radius and cutoff. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open Annular Ricci5.LocalMetric.ShiftedSlice

theorem cone_center_matrix (P : BackgroundScale) (b : Tip) (i : Bool)
    {r : ℝ} (hr : 0 < r) {z : C2} (unit : flatNorm z = 1) :
    (SchauderPatch.cone b i r z).metric P (coord z) =
      polar (flatEnergy (momentumN ((P.a/r)^4) (r^2/P.S) 1)
        (densityN ((P.a/r)^4) (r^2/P.S) 1) z) := by
  rw [SchauderPatch.metric,Dilation.metric,Dilation.coord,zero_add,annulus,map_smul,
    ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  funext v
  rw [energy_scale P hr,shellEnergy,unit]

theorem flat_center_inverse (P : BackgroundScale) (x : E) (i j : I) :
    |((SchauderPatch.flat x).metric P x)⁻¹ i j| ≤ 1 := by
  by_cases h : i = j <;> simp [SchauderPatch.metric,FlatCone.flatMetric,h]

end Ricci5.Kummer.RealGeometry
