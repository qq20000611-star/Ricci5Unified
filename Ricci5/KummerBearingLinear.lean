import Ricci5.KummerBearingVector

/-! # The Cartesian connection is linear in the period rate and jointly smooth -/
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

def field (v : Spin) (q : C2) : Spin →L[ℝ] C2 :=
  bundle (fun w => vector v w q)
    (by
      intro w t
      simp only [vector,skew,map_add,mul_add,add_mul,add_sub_add_comm,smul_add])
    (by
      intro r w
      simp only [vector,skew,map_smul,Algebra.mul_smul_comm,smul_mul_assoc,←smul_sub,
        smul_comm r])

theorem apply_field (v w : Spin) (q : C2) : field v q w = vector v w q := rfl

theorem field_zero (q : C2) : field 0 q = 0 := by
  apply ContinuousLinearMap.ext; intro w
  simp [apply_field,vector,skew]

theorem field_smooth (k : 0 < flatNorm (A p)) (n : ContDiffAt ℝ ∞ f p)
    (g : ContDiffAt ℝ ∞ A p) :
    ContDiffAt ℝ ∞ (fun y => field (f y) (A y)) p := by
  have z : ContDiffAt ℝ ∞ (fun y => Horizon.square (f y)) p := by unfold Horizon.square; fun_prop
  have l : ContDiffAt ℝ ∞ (fun y => flatNorm (A y)) p := by
    simp only [flatNorm,Complex.normSq_eq_norm_sq]
    exact ((contDiff_norm_sq ℂ).contDiffAt.comp _ g.fst).add
      ((contDiff_norm_sq ℂ).contDiffAt.comp _ g.snd)
  have e : 0 ≤ Horizon.square (f p) := by rw [Horizon.square_eq]; exact sq_nonneg _
  have a := ALE.root_pos e k
  have b : ContDiffAt ℝ ∞ (fun y => ALE.root (Horizon.square (f y)) (flatNorm (A y))) p :=
    ((l.pow 2).add z).sqrt (by exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos k) e).ne')
  have d : ContDiffAt ℝ ∞ (fun y => ALE.deficit (Horizon.square (f y)) (flatNorm (A y))) p :=
    contDiffAt_const.div (b.mul (b.add l)) (mul_pos a (add_pos a k)).ne'
  apply linear_smooth; intro w
  simp only [apply_field,vector]
  apply d.smul
  unfold skew
  fun_prop

end Ricci5.Bearing
