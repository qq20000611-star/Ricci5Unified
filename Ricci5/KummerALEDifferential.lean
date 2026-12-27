import Ricci5.KummerALECartan

/-! # Matrix calculus for the two material derivatives in dimension four -/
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

def Rate (Q : ℝ → Mat4) (C : Mat4) (t : ℝ) := ∀ i j, HasDerivAt (fun w => Q w i j) (C i j) t

theorem Rate.mul (f : Rate Q C t) (g : Rate R D t) :
    Rate (fun w => Q w * R w) (C * R t + Q t * D) t := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (f i k).fun_mul (g k j)

theorem Rate.tr (f : Rate Q C t) : Rate (fun w => (Q w)ᵀ) Cᵀ t := fun i j => f j i

theorem Rate.const (C : Mat4) (t : ℝ) : Rate (fun _ => C) 0 t :=
  fun _ _ => hasDerivAt_const _ _

def DMat (P : Space4 → Mat4) (x : Space4) := ∀ i j, DifferentiableAt ℝ (fun y => P y i j) x
def gradient (P : Space4 → Mat4) (x : Space4) (l : Fin 4) : Mat4 :=
  fun i j => ∂ (fun y => P y i j) l x
def along (P : Space4 → Mat4) (V : Space4 → Space4) (x : Space4) : Mat4 :=
  ∑ l, V x l • gradient P x l
def vectorJac (V : Space4 → Space4) (x : Space4) : Mat4 :=
  fun i j => ∂ (fun y => V y i) j x

theorem DMat.mul (p : DMat P x) (g : DMat G x) : DMat (fun y => P y * G y) x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun l _ => (p i l).mul (g l j)

theorem DMat.tr (p : DMat P x) : DMat (fun y => (P y)ᵀ) x := fun i j => p j i

theorem grad_mul (p : DMat P x) (g : DMat G x) (l : Fin 4) :
    gradient (fun y => P y * G y) x l = gradient P x l * G x + P x * gradient G x l := by
  ext i j
  simp only [gradient,Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  rw [partial_sum_at (f:=fun k y => P y i k * G y k j) (fun k => (p i k).mul (g k j))]
  exact Finset.sum_congr rfl fun k _ => partial_mul_at (p i k) (g k j) l

theorem along_mul (p : DMat P x) (g : DMat G x) (V : Space4 → Space4) :
    along (fun y => P y * G y) V x = along P V x * G x + P x * along G V x := by
  simp only [along,grad_mul p g,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,Finset.sum_add_distrib]

theorem along_tr (P : Space4 → Mat4) (V : Space4 → Space4) (x : Space4) :
    along (fun y => (P y)ᵀ) V x = (along P V x)ᵀ := by
  rw [along,along,Matrix.transpose_sum]
  simp only [Matrix.transpose_smul]
  rfl

end Ricci5.ALE
