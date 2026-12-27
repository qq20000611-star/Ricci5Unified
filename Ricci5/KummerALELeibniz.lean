import Ricci5.KummerALEDifferential

/-! # Transport of coordinate components of a symmetric two-tensor -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

def rows (P : Space4 → Mat4) (V : Space4 → Space4) (x : Space4) : Mat4 :=
  fun i j => rowLie V (fun y => P y i) x j

theorem rows_eq (P : Space4 → Mat4) (V : Space4 → Space4) (x : Space4) :
    rows P V x = along P V x + P x * vectorJac V x := by
  ext i j
  simp only [rows,rowLie,along,Matrix.sum_apply,Matrix.mul_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,gradient,vectorJac,Finset.sum_add_distrib]
  simp only [mul_comm (∂ _ _ _)]

def lie (G : Space4 → Mat4) (V : Space4 → Space4) (x : Space4) : Mat4 :=
  lieMetric G V x

theorem lie_eq (G : Space4 → Mat4) (V : Space4 → Space4) (x : Space4) :
    lie G V x = along G V x + material (vectorJac V x) (G x) := by
  ext i j
  simp only [lie,lieMetric,material,along,Matrix.sum_apply,Matrix.mul_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,gradient,vectorJac,Matrix.transpose_apply,Finset.sum_add_distrib]
  simp only [add_assoc,mul_comm (∂ _ _ _)]

def inBasis (P M : Mat4) := Pᵀ * M * P

theorem lie_basis (p : DMat P x) (g : DMat G x) (V : Space4 → Space4) :
    lie (fun y => inBasis (P y) (G y)) V x =
      ((rows P V x)ᵀ * G x + (P x)ᵀ * along G V x) * P x + (P x)ᵀ * G x * rows P V x := by
  rw [lie_eq,rows_eq,Matrix.transpose_add,Matrix.transpose_mul]
  simp only [inBasis,material,along_mul (p.tr.mul g) p,along_mul p.tr g,along_tr]
  noncomm_ring

theorem moving_basis (p : DMat P x) (g : DMat G x)
    (q : Rate Q (L * P x + rows P V x) t) (r : Rate R (C + along G V x) t)
    (e : Q t = P x) (m : R t = G x) :
    Rate (fun y => inBasis (Q y) (R y))
      (inBasis (P x) (C + material L (G x)) + lie (fun y => inBasis (P y) (G y)) V x) t := by
  have k := (q.tr.mul r).mul q
  rw [e,m] at k
  rw [lie_basis p g]
  convert k using 1
  · rfl
  unfold inBasis material
  rw [Matrix.transpose_add,Matrix.transpose_mul]
  noncomm_ring

end Ricci5.ALE
