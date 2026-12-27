import Ricci5.KummerA1FrozenDerivative

/-! # Uniform Taylor estimate with a nearby centre and unfrozen pointwise expansion -/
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


theorem GaugeJet.frozen_value (h : GaugeJet (cyl S T L) Z A W)
    (f : Reg (cyl S T L) a 1 (W i.succ)) :
    ∃ C, 0 < C ∧ ∀ z ∈ cyl S T L, 0 < rad z → ∀ y ∈ cyl S T L, y ∈ back z →
      |remainder W (W₁ Z A) i z y| ≤ C * rad z^(1+a) := by
  obtain ⟨C,c,b⟩ := h.frozen_grad f
  refine ⟨10*C,by positivity,fun z g r y e v => ?_⟩
  have t : Smooth (cyl S T L) (remainder W (W₁ Z A) i z) :=
    f.smooth.sub (smooth_frozen _ _ _ _)
  have u := t.space (cyl_convex _ _ _) (axis_in e) e rfl
    (fun _ l => b z g r _ (path_in (cyl_convex _ _ _) (axis_in e) e l) (axis_near_path v l))
  rw [h.vanish i z y e,sub_zero,normal_gap] at u
  rw [Real.rpow_add r,Real.rpow_one]
  exact u.trans ((mul_le_mul_of_nonneg_left (back_rad v) (by positivity)).trans_eq (by ring))

theorem GaugeJet.pointwise (h : GaugeJet (cyl S T L) Z A W)
    (f : Reg (cyl S T L) a 1 (W i.succ)) :
    Decay (cyl S T L) (1+a) (fun z => remainder W (W₁ Z A) i z z) := by
  obtain ⟨C,c,b⟩ := h.frozen_value f
  refine ⟨C,c,fun z e => ?_⟩
  rcases (rad_nn z).eq_or_lt with t|t
  · have n : z = axis z := Prod.ext rfl (sub_eq_zero.mp (norm_eq_zero.mp t.symm))
    have u := (congrArg (remainder W (W₁ Z A) i z) n).trans (h.vanish i z z e)
    change |remainder W (W₁ Z A) i z z| ≤ C * rad z^(1+a)
    rw [u,abs_zero]
    exact mul_nonneg c.le (Real.rpow_nonneg (rad_nn _) _)
  exact b z e t z e (back_self z)

end Ricci5.Kummer.AxisChart
