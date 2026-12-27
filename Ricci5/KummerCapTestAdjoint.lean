import Ricci5.KummerCapTestCross

/-! # Symmetry of the actual curvature action and the transverse Green current -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

theorem flip_curvature (a r : ℝ) (A B : Mat4) :
    contract A (curvatureAction a r B) = contract B (curvatureAction a r A) := by
  simp only [curvatureAction_formula,contract_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have s : (generator n)ᵀ = -generator n :=
    left_skew ⟨_,rfl⟩
  rw [contract_flip,scale_contract,contract_flip B,scale_contract,
    contract_flip _ A,contract_trace,contract_trace]
  simp only [Matrix.transpose_mul,s,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (generator n),Matrix.mul_assoc,Matrix.mul_assoc]

def current (a : ℝ) (P H : FrameJet.Field) := cross a P H - cross a H P

theorem current_diff (ha : 0 < a) (m : x ∈ chart a) (p : C2 P x) (h : C2 H x) :
    VD (current a P H) x := fun i =>
  (cross_diff ha m p h i).sub (cross_diff ha m h p i)

theorem div_current (ha : 0 < a) (m : x ∈ chart a) (p : C2 P x) (h : C2 H x) :
    divergence a (current a P H) x =
      contract (P x) (tensorLichnerowicz a H x) - contract (H x) (tensorLichnerowicz a P x) := by
  have sub {U V : VField} (p : VD U x) (q : VD V x) :
      divergence a (U-V) x = divergence a U x - divergence a V x := by
    simp only [divergence,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [vecNabla,Pi.sub_apply,Pi.add_apply,Matrix.mulVec_sub,dir,
      fderiv_fun_sub (p i) (q i),_root_.sub_apply]
    ring
  rw [current,sub (cross_diff ha m p h) (cross_diff ha m h p),
    div_cross ha m p h,div_cross ha m h p]
  simp only [tensorLichnerowicz,contract_plus,contract_flip (frameNabla a P _ _),
    flip_curvature a _ (P x)]
  ring

end Ricci5.CapTest
