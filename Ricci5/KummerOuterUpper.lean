import Ricci5.KummerOuterPole

/-! # Test functions at all positive radii, including exactly at the cut radius -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

theorem local_radius (p : B.radius.ρ x < B.ι) :
    ∃ v : E, ∀ᶠ y in 𝓝 x, B.radius.ρ y = ‖off (y-v)‖ := by
  obtain ⟨v,h,q⟩ := B.representative p
  have c : Continuous (fun y : E => ‖off (y-v)‖) := by fun_prop
  rw [← off_norm] at q
  rw [q] at p
  refine ⟨v,?_⟩
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds p)] with y d
  have b := B.by_mark h (y-v)
  rw [sub_add_cancel] at b
  exact b.trans ((B.chart _ ((off_norm _).symm.trans_le (le_of_lt d))).trans (off_norm _).symm)

theorem upper_exists (p : 0 < B.radius.ρ x) : Nonempty (UpperTest B x) := by
  by_cases j : cap B < (B.radius.ρ x)^2
  · refine ⟨⟨fun _ => bubble (pen B) (cap B),fun _ => 0,?_,?_,fun _ => Curves.constant _,?_⟩⟩
    · simp only [poleValue,depth,min_eq_right j.le]
    · filter_upwards [((B.radius.cont.pow 2).continuousAt (x:=x)).eventually (lt_mem_nhds j)]
        with y u
      change cap B < (B.radius.ρ y)^2 at u
      exact le_of_eq (by rw [poleValue,depth,min_eq_right (le_of_lt u)])
    simpa using charge_pos B
  have g : (B.radius.ρ x)^2 ≤ (B.ι/2)^2 := not_lt.mp j
  obtain ⟨v,h⟩ := local_radius (B:=B) (x:=x) (by nlinarith [B.injective])
  have w := h.self_of_nhds
  have n : off (x-v) ≠ 0 := norm_pos_iff.mp (w ▸ p)
  refine ⟨⟨fun y => bubble (pen B) (‖off (y-v)‖^2),
    fun i => curvature (pen B) (hit (x-v) i) (tick i) (‖off (x-v)‖^2),?_,?_,?_,?_⟩⟩
  · rw [poleValue,depth,min_eq_left (not_lt.mp j),w]
  · filter_upwards [h,B.radius.cont.continuousAt.eventually (lt_mem_nhds p)] with y e a
    rw [← e]
    exact support_le B (sq_pos_of_pos a)
  · intro i
    have l := bubble_derivative (P:=fun r => ‖off (x-v + r • e i)‖^2)
      (by simpa only [zero_smul,add_zero] using pow_ne_zero 2 (norm_ne_zero_iff.mpr n)) (radius_line _ _) (pen B)
    simpa only [zero_smul,add_zero,add_sub_right_comm x _ v] using! l
  rw [total_curvature _ n]
  exact lt_add_one _

end Ricci5.Outer
