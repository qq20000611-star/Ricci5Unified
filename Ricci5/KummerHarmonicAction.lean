import Ricci5.KummerPeriodLinearization
import Ricci5.KummerPeriodAction

/-! The harmonic ASD conclusion of B3 for a deformation in Bianchi
gauge, at the level of actual second covariant derivatives in a normal
frame. The commutator for L_S A is derived from the one for S. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

variable {R F : Curv} {H A : Mat4}

theorem skew_curv (r : FlatRicci R) (i j) : (R i j)ᵀ= -R i j := by
  ext k l
  rw [transpose_apply,Matrix.neg_apply,r.sym i j l k,r.skew k l i j,r.sym k l i j]

theorem bracket_law (r : FlatRicci R) : covariant R H F ↔
    ∀ i j, F i j-F j i = R i j*H-H*R i j := by
  have e (i j k l) : -∑ p, (R p k i j * H p l + R p l i j * H k p) =
      (R i j*H-H*R i j) k l := by
    rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      rw [r.skew k p i j,r.sym k p i j,r.sym p l i j]
      ring
  constructor
  · intro c i j
    ext k l
    exact (c i j k l).trans (e i j k l)
  · intro b i j k l
    rw [e,← b,Matrix.sub_apply]

theorem action_covariant (r : FlatRicci R) (c : covariant R H F)
    (p : ∀ i j, R i j*A=A*R i j) :
    covariant R (action H A) (fun i j => action (F i j) A) := by
  apply (bracket_law r).mpr
  intro i j
  have d (X Y : Mat4) : action X A - action Y A=action (X-Y) A := by
    rw [action,action,action,Matrix.sub_mul,transpose_sub,Matrix.mul_sub]
    abel
  rw [d,(bracket_law r).mp c,action,action,transpose_sub,transpose_mul,
    transpose_mul,skew_curv r]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  rw [p i j,← Matrix.mul_assoc (R i j) A,p i j,Matrix.mul_assoc]
  abel

theorem action_skew (h : Aᵀ= -A) (S : Mat4) :
    (action S A)ᵀ= -action S A := by
  rw [action,transpose_add,transpose_mul,transpose_mul,transpose_transpose,h,
    Matrix.mul_neg,Matrix.neg_mul,neg_add_rev]

theorem as_skew (h : Aᵀ= -A) (S : Mat4) : action S A=J A S-(J A S)ᵀ := by
  rw [action,J,transpose_mul,transpose_transpose,h,Matrix.mul_neg,sub_neg_eq_add,add_comm]

theorem lap_skew (r : FlatRicci R) (S : Mat4) (Q : Fin 4 → Mat4) :
    lap R (S-Sᵀ) (fun i => Q i-(Q i)ᵀ) = lap R S Q - (lap R S Q)ᵀ := by
  have sub (X Y : Mat4) : curvature R (X-Y)=curvature R X-curvature R Y := by
    ext i j
    simp only [curvature,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [lap,lap,Finset.sum_sub_distrib,← transpose_sum,sub,← transpose_curvature r.sym,
    smul_sub,transpose_sub,transpose_neg,transpose_smul]
  abel

theorem harmonic_action (r : FlatRicci R) (c : covariant R H F)
    (h : Hᵀ=H) (t : trace H=0) (a : ∀ i j, (F i j)ᵀ=F i j)
    (fam : twiceRicci F=0) (gauge : dBianchi F=0)
    (v : Fin 3 → ℝ) (p : ∀ i j, R i j*rightQuaternion v=rightQuaternion v*R i j) :
    NegativeForm (action H (rightQuaternion v)) ∧
      exteriorLap (fun i j => action (F i j) (rightQuaternion v))=0 := by
  refine ⟨switches h t v,?_⟩
  have z := (positive_quaternion v).1
  rw [weitzenbock r (action_covariant r c p) (action_skew z H) (fun i j => action_skew z (F i j))]
  simp only [as_skew z]
  rw [lap_skew r,kernel_J r.sym p (in_kernel r c h a fam gauge),transpose_zero,sub_zero]

end Ricci5.PeriodMoments.PeriodForm
