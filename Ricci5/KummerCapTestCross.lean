import Ricci5.KummerKatoLocalStokes

/-! # Polarized connection divergence on the Eguchi–Hanson space -/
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

def cross (a : ℝ) (P H : FrameJet.Field) (x : Space4) (i : Fin 4) :=
  contract (P x) (frameNabla a H i x)

theorem cross_diff (ha : 0 < a) (m : x ∈ chart a) (p : C2 P x) (h : C2 H x) :
    VD (cross a P H) x :=
  fun i => contract_diff (FD_of_C2 p) (nabla_diff ha m h i)

theorem cross_trace (ha : 0 < a) (m : x ∈ chart a) (p : C2 P x) (h : C2 H x) (i : Fin 4) :
    vecNabla a (cross a P H) i x i =
      contract (frameNabla a P i x) (frameNabla a H i x) +
        contract (P x) (hess a H x i i) := by
  unfold vecNabla cross
  rw [Pi.add_apply,contract_rule a (FD_of_C2 p) (nabla_diff ha m h i),
    add_assoc,hess]
  congr 1
  have sub (A B C : Mat4) : contract A (B-C) = contract A B - contract A C := by
    simp only [contract,colDot,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [sub,contract_sum,sub_eq_add_neg,Matrix.mulVec,dotProduct,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [contract_flip _ (frameConnection a (x 0) i j i • _),scale_contract,contract_flip (frameNabla a H j x)]
  have e : frameConnection a (x 0) i i j = -frameConnection a (x 0) i j i :=
    congrArg (fun A : Mat4 => A j i) (frame_skew _ _ _)
  rw [e,neg_mul]

theorem div_cross (ha : 0 < a) (m : x ∈ chart a) (p : C2 P x) (h : C2 H x) :
    divergence a (cross a P H) x =
      (∑ i, contract (frameNabla a P i x) (frameNabla a H i x)) + contract (P x) (frameRoughLaplacian a H x) := by
  rw [FrameJet.divergence,← frame_trace,contract_sum]
  simp only [cross_trace ha m p h,Finset.sum_add_distrib]

end Ricci5.CapTest
