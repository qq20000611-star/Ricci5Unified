import Ricci5.KummerPipeContact
import Ricci5.KummerPipeSupport

/-! # Comparison on the full punctured product by compact maximization -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

structure Trial (T M : ℝ) (F : Field) : Prop where
  nn : 0 ≤ M
  bound : ∀ z ∈ side T, F z ≤ M / ‖off z.2‖
  cont : ContinuousOn F (side T)
  heat : ∀ z ∈ side T, 0 < z.1 → Heated F z

theorem regular (M ε : ℝ) : ContinuousOn (roof M ε) (side T) := by
  intro z h
  have v : ‖off z.2‖^2 ≠ 0 := (sq_pos_of_pos h.2).ne'
  have l : Real.sqrt (u z) ≠ 0 := (Real.sqrt_pos.mpr (positive h)).ne'
  apply ContinuousAt.continuousWithinAt
  unfold roof flow drift bubble
  have a : ContinuousAt u z := by unfold u; fun_prop
  fun_prop (disch := assumption)

theorem start (x : E) (M ε : ℝ) (v : 0 < ε) : M / ‖off x‖ ≤ roof M ε (0,x) := by
  simp only [roof,flow,u,add_zero,Real.sqrt_sq (norm_nonneg _),drift_eq,mul_zero,
    div_eq_mul_inv]
  exact le_add_of_nonneg_right (by positivity)

namespace Trial
variable (h : Trial T M F)
include h

theorem upper (c : 0 ≤ C) (i : ∀ x, 0 < ‖off x‖ → F (0,x) ≤ C / ‖off x‖)
    (v : 0 < ε) (m : y ∈ side T) : F y ≤ roof C ε y := by
  by_contra! b
  have j := support h.nn c v m (b.trans_le (h.bound y m))
  have f := (h.cont.sub (regular C ε)).mono (sub (T:=T) h.nn v)
  obtain ⟨z,k,u⟩ := (compact T M ε).exists_isMaxOn ⟨y,j⟩ f
  have g := sub h.nn v k
  have a : 0 < F z - roof C ε z := (sub_pos.mpr b).trans_le (u j)
  have l : 0 < z.1 := by
    rcases g.1.1.eq_or_lt with e|e
    · have w := (i z.2 g.2).trans (start z.2 C ε v)
      rw [e,Prod.mk.eta] at w
      exact False.elim ((not_lt.mpr w) (sub_pos.mp a))
    exact e
  apply Contact.impossible (z:=z) (T:=T) _ (h.heat z g l) c v
  refine ⟨g,l,fun x r => ?_⟩
  rcases le_or_gt (F x) (roof C ε x) with q|q
  · exact (sub_nonpos.mpr q).trans a.le
  exact u (support h.nn c v r (q.trans_le (h.bound x r)))

end Trial

end Ricci5.Pipe
