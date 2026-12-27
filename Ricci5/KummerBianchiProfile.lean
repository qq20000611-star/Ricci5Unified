import Ricci5.KummerParametricSpatial
import Ricci5.KummerRoughSystem
import Ricci5.ShiftedSliceBianchi

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint smoothness of the full Bianchi operator. In the derivative of
the trace both the inverse matrix and the tensor vary in space. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder LocalMetric LocalMetric.ShiftedSlice
local notation "∞" => (⊤ : ℕ∞)
local notation "D" => partialDeriv

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem profile_inverse_smooth {A : X → CoordinateMatrix 4} {z : X}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) (det : (A z).det ≠ 0) (i j : I) :
    ContDiffAt ℝ ∞ (fun w => (A w)⁻¹ i j) z := by
  have smooth_det {B : X → CoordinateMatrix 4}
      (hb : ∀ k l, ContDiffAt ℝ ∞ (fun w => B w k l) z) :
      ContDiffAt ℝ ∞ (fun w => (B w).det) z := by
    simp_rw [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun k _ => hb (σ k) k
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ((smooth_det h).inv det).mul
  apply smooth_det
  intro k l
  by_cases eq : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne eq]
    exact h k l

theorem bianchi_profile_smooth {g T : (ℝ × X) → SecondOrder.MetricField}
    {z : (ℝ × X) × E}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun w : (ℝ × X) × E => g w.1 w.2 i j) z)
    (ht : ∀ i j, ContDiffAt ℝ ∞ (fun w : (ℝ × X) × E => T w.1 w.2 i j) z)
    (pos : (g z.1 z.2).PosDef) (j : I) :
    ContDiffAt ℝ ∞ (fun w : (ℝ × X) × E =>
      LocalMetric.ShiftedSlice.bianchi (g w.1) (T w.1) w.2 j) z := by
  have inv := profile_inverse_smooth (A:=fun w : (ℝ × X) × E => g w.1 w.2) hg pos.det_pos.ne'
  have part (i k l : I) : ContDiffAt ℝ ∞
      (fun w : (ℝ × X) × E => D (fun y => g w.1 y k l) i w.2) z :=
    (spatial_smooth (hg k l)).clm_apply contDiffAt_const
  have gamma (l i k : I) : ContDiffAt ℝ ∞
      (fun w : (ℝ × X) × E => christoffel (g w.1) w.2 l i k) z :=
    contDiffAt_const.mul (ContDiffAt.sum (s:=Finset.univ) fun a _ =>
      (inv l a).mul (((part i k a).add (part k i a)).sub (part a i k)))
  have nabla (i k : I) : ContDiffAt ℝ ∞
      (fun w : (ℝ × X) × E => nablaTensor (g w.1) (T w.1) w.2 i j k) z := by
    unfold nablaTensor
    apply ContDiffAt.sub
    · apply ContDiffAt.sub
      · exact (spatial_smooth (ht j k)).clm_apply contDiffAt_const
      · exact ContDiffAt.sum fun l _ => (gamma l i j).mul (ht l k)
    · exact ContDiffAt.sum fun l _ => (gamma l i k).mul (ht j l)
  have tr : ContDiffAt ℝ ∞ (fun w : (ℝ × X) × E => fibreTrace (g w.1) (T w.1) w.2) z := by
    simp only [fibreTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (inv i k).mul (ht k i)
  unfold bianchi fibreDiv
  apply ContDiffAt.sub
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (inv i k).mul (nabla i k)
  · exact ((spatial_smooth tr).clm_apply contDiffAt_const).div_const 2

end Ricci5.Kummer.RealGeometry
