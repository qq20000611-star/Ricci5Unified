import Ricci5.KummerA1FrozenValue

/-! # Scaled parabolic first norm for the frozen Taylor error -/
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


theorem GaugeJet.frozen_norm (h : GaugeJet (cyl S T L) Z A W)
    (f : Reg (cyl S T L) a 1 (W i.succ)) :
    Boxes (cyl S T L) a 1 (1+a) (remainder W (W₁ Z A) i) := by
  apply boxes_one
  · obtain ⟨C,c,v⟩ := h.frozen_value f
    exact ⟨C,c,fun z g y e => v z g.mem g.pos y (g.inside e) e⟩
  · intro j
    obtain ⟨C,c,v⟩ := h.frozen_grad f
    refine ⟨C,c,fun z g y e => ?_⟩
    rw [add_sub_cancel_left]
    exact v z g.mem g.pos y (g.inside e) (axis_near_back e) j
  · intro j
    obtain ⟨C,c,v⟩ := (f.dx j).h
    refine ⟨C,c,fun z g x u y e r d l => ?_⟩
    rw [h.derivative f.smooth g.mem (g.inside e),h.derivative f.smooth g.mem (g.inside u),
      sub_sub_sub_cancel_right,add_sub_cancel_left,sub_self,Real.rpow_zero,mul_one]
    exact v (g.inside u) (g.inside e) d l
  obtain ⟨C,c,v⟩ := f.tick (by decide)
  refine ⟨C,c,fun z g x u y e r d l t => ?_⟩
  have m : frozen (W₁ Z A) i z y = frozen (W₁ Z A) i z x := by simp only [frozen,sp,t]
  simp only [remainder,Pi.sub_apply,m,sub_sub_sub_cancel_right,add_sub_cancel_left,sub_self,
    Real.rpow_zero,mul_one]
  exact v (g.inside u) (g.inside e) d l t

theorem RegularChart.frozen_norm (h : RegularChart S T R L a G Z A φ) (p : Fraction a) (i : N) :
    Boxes (cyl S T L) a 1 (1+a) (remainder (gauge φ) (W₁ Z A) i) :=
  (h.gauge_jet p).frozen_norm (h.reg_gauge p i.succ)

theorem RegularChart.unfrozen (h : RegularChart S T R L a G Z A φ) (p : Fraction a) (i : N) :
    Decay (cyl S T L) (1+a) (fun z => remainder (gauge φ) (W₁ Z A) i z z) :=
  (h.gauge_jet p).pointwise (h.reg_gauge p i.succ)

end Ricci5.Kummer.AxisChart
