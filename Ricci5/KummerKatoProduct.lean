import Ricci5.KummerKatoBochner

/-! # Scalar chain rules and divergence of a Wronskian in the adapted frame -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

def grad (f : Space4 → ℝ) (x : Space4) : Space4 := fun i => dir 1 i f x
def times (f : Space4 → ℝ) (U : VField) : VField := fun x => f x • U x

theorem dir_comp (u : HasDerivAt l a (f x)) (h : DifferentiableAt ℝ f x) (i : Fin 4) :
    dir 1 i (l ∘ f) x = a * dir 1 i f x := by
  have w := (u.comp_hasFDerivAt x h.hasFDerivAt).fderiv
  rw [dir,w]
  rfl

theorem times_diff (h : DifferentiableAt ℝ f x) (p : VD U x) : VD (times f U) x :=
  fun i => h.mul (p i)

theorem times_div (h : DifferentiableAt ℝ f x) (p : VD U x) :
    divergence 1 (times f U) x = f x * divergence 1 U x + grad f x ⬝ᵥ U x := by
  simp only [divergence,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vecNabla,times,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_smul]
  rw [dir_mul _ i h (p i)]
  change _ = _ + dir 1 i f x * U x i
  ring

theorem minus_div (p : VD U x) (q : VD V x) :
    divergence 1 (U-V) x = divergence 1 U x - divergence 1 V x := by
  simp only [divergence,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vecNabla,Pi.sub_apply,Pi.add_apply,Matrix.mulVec_sub,dir,
    fderiv_fun_sub (p i) (q i),_root_.sub_apply]
  ring

def wronskian (f g : Space4 → ℝ) (U V : VField) := times f V - times g U

theorem green (h : DifferentiableAt ℝ f x) (k : DifferentiableAt ℝ g x)
    (p : VD U x) (q : VD V x) (d : grad f x = U x) (e : grad g x = V x) :
    divergence 1 (wronskian f g U V) x =
      f x * divergence 1 V x - g x * divergence 1 U x := by
  rw [wronskian,minus_div (times_diff h q) (times_diff k p),times_div h q,times_div k p,d,e,
    dotProduct_comm,add_sub_add_right_eq_sub]

end Ricci5.Kato
