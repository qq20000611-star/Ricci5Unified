import Ricci5.KummerA1GaugeBase

/-! # Differentiating the coordinate velocity equation on the fixed line -/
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


theorem Velocity.dx [OpenD D] (v : Velocity D φ W) (p : smoothMap D φ)
    (w : ∀ i, Smooth D (W i)) (e : z ∈ D) (b c : Ix) :
    (∑ j, (X b (jac φ c j) z * W j z + jac φ c j z * X b (W j) z)) =
      X b (Dt (part φ c)) z := by
  have f : EqOn (fun y => ∑ j, (jac φ c j * W j) y) (Dt (part φ c)) D :=
    fun _ q => v _ q c
  have h := pd_congr f (some b) e
  rw [pd_sum Finset.univ (fun j _ => (smooth_jac p c j).mul (w j)) _ e] at h
  simpa only [fun j => (smooth_jac p c j).pmul (w j) (some b) e,Pi.add_apply,Pi.mul_apply]
    using! h

theorem FirstJet.velocity_dx (h : FirstJet (cyl S T L) Z A φ) (m : smoothMap (cyl S T L) φ)
    (v : Velocity (cyl S T L) φ W) (w : ∀ i, Smooth (cyl S T L) (W i))
    (e : z ∈ cyl S T L) (p : X 0 Z z ≠ 0) (q : (mat A z)⁻¹ * mat A z = 1) (i j : N) :
    (∑ k : N, A i k z * X j.succ (W k.succ) (axis z)) = normalDrift Z A i j z := by
  have f := m.part i.succ
  have r := v.dx m w (axis_in e) j.succ i.succ
  have u : jac φ i.succ 0 (axis z) = 0 := h.pd_off m (Or.inl rfl) e i
  have a₁ : X j.succ (jac φ i.succ 0) (axis z) = X 0 (A i j) z :=
    (f.swap _ _ (axis_in e)).trans (h.pd_block m (Or.inl rfl) e i j)
  have a₂ : X j.succ (Dt (part φ i.succ)) (axis z) = Dt (A i j) z :=
    (f.swap _ _ (axis_in e)).trans (h.pd_block m (Or.inr rfl) e i j)
  simp only [Fin.sum_univ_succ (n:=4),u,a₁,a₂,h.velocity_n m v e q,h.velocity_z m v e p,
    h.normal _ e,zero_mul,mul_zero,add_zero,zero_add] at r
  exact eq_sub_of_add_eq' r

end Ricci5.Kummer.AxisChart
