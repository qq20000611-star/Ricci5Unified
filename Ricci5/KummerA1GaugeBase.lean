import Ricci5.KummerA1Gauge

/-! # Axis values for any time gauge with the stated first spatial jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


theorem FirstJet.velocity_z (h : FirstJet (cyl S T L) Z A φ) (m : smoothMap (cyl S T L) φ)
    (v : Velocity (cyl S T L) φ W) (e : z ∈ cyl S T L) (p : X 0 Z z ≠ 0) :
    W 0 (axis z) = w₀ Z z := by
  have u : jac φ 0 0 (axis z) = X 0 Z z := h.pd_axis m (Or.inl rfl) e
  have t : Dt (part φ 0) (axis z) = Dt Z z := h.pd_axis m (Or.inr rfl) e
  have r := v _ (axis_in e) 0
  simp only [Fin.sum_univ_succ (n:=4),h.zero z e,zero_mul,Finset.sum_const_zero,add_zero,u,t] at r
  rw [w₀,Pi.div_apply,eq_div_iff p,mul_comm,r]

theorem FirstJet.velocity_n (h : FirstJet (cyl S T L) Z A φ) (m : smoothMap (cyl S T L) φ)
    (v : Velocity (cyl S T L) φ W) (e : z ∈ cyl S T L)
    (p : (mat A z)⁻¹ * mat A z = 1) (i : N) : W i.succ (axis z) = 0 := by
  let w := fun i : N => W i.succ (axis z)
  have g : mat A z *ᵥ w = 0 := by
    funext j
    have u : jac φ j.succ 0 (axis z) = 0 := h.pd_off m (Or.inl rfl) e j
    have t : Dt (part φ j.succ) (axis z) = 0 := h.pd_off m (Or.inr rfl) e j
    have r := v _ (axis_in e) j.succ
    simp only [Fin.sum_univ_succ (n:=4),h.normal z e,zero_mul,zero_add,u,t] at r
    exact r
  have b := Matrix.mulVec_mulVec w (mat A z)⁻¹ (mat A z)
  rw [g,p,Matrix.one_mulVec,Matrix.mulVec_zero] at b
  exact (congrFun b i).symm

end Ricci5.Kummer.AxisChart
