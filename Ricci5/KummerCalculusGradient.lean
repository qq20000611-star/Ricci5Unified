import Ricci5.KummerCalculusVector

/-! # Scalar chain rules for the spatial derivatives and one-sided time rate -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Calculus

open Kummer.AxisHeat AtlasHeat Parametrix
open ProductAtlas (Mild mild)
variable {I : Type} [Fintype I] {T α : ℝ} {F : I → Field} {φ : (I → ℝ) → ℝ} {z : Y}

open scoped Classical

def partialAt (φ : (I → ℝ) → ℝ) (i : I) (x : I → ℝ) := fderiv ℝ φ x (Pi.single i 1)

theorem sum_gradient (φ : (I → ℝ) → ℝ) (x v : I → ℝ) :
    fderiv ℝ φ x v = ∑ i, partialAt φ i x * v i := by
  have h : (∑ i, v i • Pi.single i (1:ℝ)) = v := by
    ext i; simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; arg 2; rw [←h]
  simp [partialAt,mul_comm]

theorem spatial (h : ∀ i, SpatialAt (F i) z) (s : DifferentiableAt ℝ φ (vec F z)) :
    SpatialAt (post φ F) z ∧ ∀ j, ds j (post φ F) z =
      ∑ i, post (partialAt φ i) F z * ds j (F i) z := by
  have d : HasFDerivAt (fun y => vec F (z.1,y))
      (ContinuousLinearMap.pi fun i => fderiv ℝ (slice (F i) z.1) z.2) z.2 :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  have a := s.hasFDerivAt.comp z.2 d
  refine ⟨a.differentiableAt,fun j => ?_⟩
  exact (DFunLike.congr_fun a.fderiv (e j)).trans (sum_gradient _ _ _)

theorem temporal (m : z ∈ slab T) (p : 0 < T) (h : ∀ i, Smooth T (F i) z)
    (s : DifferentiableAt ℝ φ (vec F z)) :
    rate T (post φ F) z = ∑ i, post (partialAt φ i) F z * rate T (F i) z := by
  have a : HasDerivWithinAt (fun t => vec F (t,z.2)) (fun i => rate T (F i) z)
      (Icc 0 T) z.1 :=
    hasDerivWithinAt_pi.mpr fun i => (h i).time.hasDerivWithinAt
  exact ((s.hasFDerivAt.comp_hasDerivWithinAt z.1 a).derivWithin
    (uniqueDiffOn_Icc p _ m)).trans (sum_gradient _ _ _)

end Ricci5.Calculus
