import Ricci5.KummerBearingVector
import Ricci5.KummerCanvasPlate

/-! # Reading the exact Cartesian metric from its stacked coefficients -/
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

open ProductAtlas
open BaseMetric (placed height lateral)

def read (H : Fibre) : Mark.Tensor :=
  bundle (fun i => (Canvas.decode H (up i)).comp up)
    (by intro i j; apply ContinuousLinearMap.ext; intro y; simp)
    (by intro c i; apply ContinuousLinearMap.ext; intro y; simp)

omit [FlatShape] in
theorem apply_read (H : Fibre) (x y : C2) :
    read H x y = value H (placed (up x)) (placed (up y)) :=
  Canvas.decode_apply H _ _

omit [FlatShape] in
theorem smooth_read : ContDiff ℝ ∞ read := by
  apply contDiff_iff_contDiffAt.mpr
  intro H
  apply linear_smooth
  intro i
  apply linear_smooth
  intro j
  simp only [apply_read,ProductAtlas.value,Spatial.form,bundle_apply,ProductAtlas.sq,Matrix.mulVec,dotProduct,Matrix.of_apply]
  fun_prop

omit [FlatShape] in
theorem sym_read (h : Fibre) : Symm (read h) :=
  fun _ _ => Canvas.decode_sym _ _ _

omit [FlatShape] in
theorem restore {M : Mark.Tensor} (h : Symm M) :
    read (BaseMetric.stack M) = M := by
  apply ContinuousLinearMap.ext; intro i
  apply ContinuousLinearMap.ext; intro j
  rw [apply_read,BaseMetric.value_stack h,BaseMetric.placed_apply,BaseMetric.placed_apply]
  simp [height,lateral,up]

def matrix (a : ℝ) (v : Spin) (q : C2) := read (Horizon.plain a v q)

theorem matrix_zero (a : ℝ) (q : C2) : matrix a 0 q = euclid := by
  rw [matrix,Horizon.plain_zero,Horizon.standard,restore euclid_symm]

theorem matrix_eq (h : Band v) (k : 0 < r) (m : 128*scale v < flatNorm (r • q)) (S : ℝ) :
    matrix (r^2/S) ((r^2)⁻¹ • v) q = Collar.metric S v (r • q) := by
  rw [matrix,←Horizon.plain_surface h k m S,restore (Collar.symmetric _ _ _)]

end Ricci5.Bearing
