import Ricci5.KummerBearingFamily
import Ricci5.KummerShelterPhysical

/-! # Exact relation of the scaled Cartesian lift with the cutoff connection -/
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

theorem normalized (h : Band v) (k : 0 < r)
    (m : 128*scale (r^2 • v) < flatNorm (r • q)) (w : Spin) (S : ℝ) :
    liftMap S (r^2 • v) (r • q) (r^2 • w) =
      r • coefficient (r^2/S) q • field v q w := by
  have p : 0 < flatNorm q := by
    rw [Annular.flatNorm_scale] at m
    exact pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ)<128)
      (h.rescale (sq_pos_of_pos k)).scale_pos).trans m) (sq_nonneg _)
  have f : fraction S (r • q) = coefficient (r^2/S) q := by
    rw [fraction,coefficient,Annular.flatNorm_scale,div_mul_eq_mul_div]
  have l := sq_pos_of_pos k
  have e : magnitude (r^2 • v)^2/r^4 = Horizon.square v := by
    rw [Horizon.square_eq,magnitude_scale _ l]
    field_simp
  rw [physical (h.rescale l) m,f,lift_scale _ l,spin_scale _ _ l,map_smul,
    ALE.shift_scale k (by rwa [isometry h.star_unit]),e,apply_field,←vector_tail h,
    map_smul,smul_comm r,vectorTail,mul_comm (Horizon.square v),mul_smul]

end Ricci5.Bearing
