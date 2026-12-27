import Ricci5.KummerBearingAxes
import Ricci5.KummerHorizonCartesian

/-! # Quadratic Cartesian formula for the far-field connection -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Bearing

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}
open Kummer.Forms
open scoped Quaternion
variable {a : ℝ} {B : ℍ}

variable [FlatShape]

open Collar

def vector (v w : Spin) (q : C2) :=
  ALE.deficit (Horizon.square v) (flatNorm q) •
    quat.symm ((1/2:ℝ) • (skew v w * quat q))

omit [FlatShape] in
theorem angular (h : Band v) (w : Spin) (q : C2) :
    Horizon.square v • rotate (PeriodFrame.lift v) (ALE.orbit (ALE.planarPart (spin v w))
      (rotate (star (PeriodFrame.lift v)) q)) =
        quat.symm ((1/2:ℝ) • (skew v w * quat q)) := by
  apply quat.injective
  rw [map_smul,rotate_quat,ALE.orbit_quaternion,rotate_quat,quat.apply_symm_apply,skew_eq h,
    smul_mul_assoc,Algebra.mul_smul_comm,smul_comm (Horizon.square v)]
  simp only [mul_assoc]

theorem vector_tail (h : Band v) (w : Spin) (q : C2) :
    Horizon.square v • vectorTail v w (Horizon.square v) q = vector v w q := by
  rw [vectorTail,ALE.endVector,isometry h.star_unit,map_smul,smul_comm,angular h]
  rfl

theorem physical (h : Band v) (m : 128*scale v < flatNorm x) (w : Spin) (S : ℝ) :
    liftMap S v x w = fraction S x • rotate (PeriodFrame.lift v)
      (ALE.tiltError (magnitude v) (spin v w) (rotate (star (PeriodFrame.lift v)) x)) := by
  have d : 2*magnitude (guide v) < flatNorm x := by rw [guide_area h]; linarith
  have n := guide_band h
  have l : 2*magnitude (guide v) < flatNorm (back (guide v) x) := by rwa [n.back_mass]
  simp only [liftMap,smul_apply,shift,bundle_apply,horizontalField]
  rw [n.rotation l,(n.outer l).1.fderiv_eq,ContinuousLinearMap.fderiv,guide_spin h,←map_sub,
    ALE.shift_error,(n.outer d).2.eq_of_nhds,guide_lift h]

end Ricci5.Bearing
