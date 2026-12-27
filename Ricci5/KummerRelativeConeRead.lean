import Ricci5.KummerRelativeWindow
import Ricci5.KummerRelativePolar
import Ricci5.KummerSchauderEquation
import Ricci5.KummerAnnularLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On every quarter-ball about a unit shell center, the actual metric
with changed cap scale is the same normalized polar profile. The
cutoff parameter can be capped at 64 for the entire ball. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open Annular Ricci5.LocalMetric.ShiftedSlice

def coneLabel (P : BackgroundScale) (r : ℝ) (z : C2) : (ℝ × ℝ) × E :=
  (((P.a/r)^4,min (r^2/P.S) 64),coord z)

theorem cone_relative_read {P Q : BackgroundScale} {r b : ℝ} (hr : 0 < r)
    (a : Q.a = P.a*b) (hS : Q.S = P.S) (k : Tip) (i : Bool) {z : C2}
    (unit : flatNorm z = 1) :
    EqOn ((SchauderPatch.cone k i r z).metric Q)
      (relativePolar (coneLabel P r z).1.1 (coneLabel P r z).1.2 b)
      (closedBall (coord z) (1/4)) := by
  intro x hx
  have center : coord z ∈ unitCenters := by
    change flatNorm (coord.symm (coord z)) = 1
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have lower := unitCenters_lower center hx
  have pos : 0 < flatNorm (coord.symm x) := by linarith
  have high : 2 < 64 * flatNorm (coord.symm x) := by linarith
  obtain ⟨hq,hd⟩ := parameter_ceiling pos high ((P.a/r)^4*b^4) (r^2/P.S)
  have amp : (Q.a/r)^4 = (P.a/r)^4*b^4 := by rw [a]; ring
  rw [SchauderPatch.metric,Dilation.metric,Dilation.coord,zero_add,annulus,map_smul,
    relativePolar]
  congr 1
  funext v
  rw [energy_scale Q hr,shellEnergy,amp,hS,hq,hd]
  rfl

end Ricci5.Kummer.RealGeometry

