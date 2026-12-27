import Ricci5.KummerKatoMetric

/-! # Covariant norm Bochner identity in the actual Eguchi–Hanson orthonormal frame -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

theorem variation_diff (ha : 0 < a) (m : x ∈ chart a) (h : C2 H x) :
    VD (variation a H) x :=
  fun i => contract_diff (FD_of_C2 h) (nabla_diff ha m h i)

theorem variation_trace (ha : 0 < a) (m : x ∈ chart a) (h : C2 H x) (i : Fin 4) :
    vecNabla a (variation a H) i x i =
      contract (frameNabla a H i x) (frameNabla a H i x) +
        contract (H x) (hess a H x i i) := by
  unfold vecNabla variation
  rw [Pi.add_apply,contract_rule a (FD_of_C2 h) (nabla_diff ha m h i),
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

theorem bochner (ha : 0 < a) (m : x ∈ chart a) (h : C2 H x) :
    divergence a (variation a H) x =
      speedSq a H x + contract (H x) (frameRoughLaplacian a H x) := by
  rw [FrameJet.divergence,← frame_trace,contract_sum]
  simp only [variation_trace ha m h,Finset.sum_add_distrib,speedSq]

theorem Static.identity (p : Static H C) (m : y ∈ regularBox 1) :
    divergence 1 (variation 1 H) (coords y) =
      speedSq 1 H (coords y) - 16/y.1^6 * sizeSq H (coords y) +
        96/y.1^6 * gap (H (coords y)) := by
  rw [bochner one_pos (coords_chart m) (p.normal.some.tensor.c2 m)]
  have k := p.equation _ m
  have r := congrArg (contract (H (coords y))) k
  rw [tensorLichnerowicz,contract_plus,curvature_gap (p.left _ m).self_of_nhds,
    show coords y 0 = y.1 by rfl, show contract (H (coords y)) 0 = 0 by simp [contract,colDot]] at r
  unfold sizeSq
  linarith only [r]

end Ricci5.Kato
