import Ricci5.KummerA1Gap

/-! # How the degree-two parabolic estimate would bound the gap -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}
open scoped Matrix.Norms.Frobenius

def StrongTime (D : Set Y) (a : ℝ) (W : VF Ix) :=
  ∀ i j : N, Kt D a (X j.succ (W i.succ))

theorem strong_of_whole {C : ℝ} (f : ∀ i : N, Whole D (jet (W i.succ)) 2 a C) :
    StrongTime D a W :=
  fun i j => Kt.of_bound ((f i).time [some j.succ] rfl)

theorem jet_tick (h : GaugeJet (cyl S T L) Z A W) (f : StrongTime (cyl S T L) a W) :
    ∃ C, 0 < C ∧ ∀ i j, Tick (cyl S T L) (W₁ Z A i j) (1+a) C := by
  obtain ⟨C,c,k⟩ := finite_constant (p:=fun n : N × N => fun C =>
      Tick (cyl S T L) (X n.2.succ (W n.1.succ)) (1+a) C)
    (fun _ _ _ t e => t.mono e) (fun n => (f _ _).imp fun _ u => u.2)
  refine ⟨C,c,fun i j z e y v r u m w => ?_⟩
  have b : (axis y).2 = (axis z).2 := by simp only [axis,w]
  rw [←h.slope _ v,←h.slope _ e]
  exact k (i,j) (axis_in e) (axis_in v) u ⟨by rw [b,sub_self,norm_zero]; exact u.le,m.time⟩ b

theorem gap_tick (h : GaugeJet (cyl S T L) Z A W) (f : StrongTime (cyl S T L) a W) :
    Kt (cyl S T L) a (gapSize Z A) := by
  obtain ⟨C,c,k⟩ := jet_tick h f
  refine ⟨4*(C+C),by positivity,fun z e y v r u m w => ?_⟩
  have b : (axis y).2 = (axis z).2 := by simp only [axis,w]
  apply (abs_norm_sub_norm_le (gap Z A y) (gap Z A z)).trans
  rw [mul_assoc]
  apply frob_bound (by positivity)
  intro i j
  simp only [gap,Matrix.sub_apply,mat_apply]
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (k i j (axis_in e) (axis_in v) u ⟨by rw [b,sub_self,norm_zero]; exact u.le,m.time⟩ b)
    (k i j (center_in e) (center_in v) u
      ⟨by simp only [center,pin,sub_self,norm_zero]; exact u.le,m.time⟩ rfl))

end Sharp

end Ricci5.Kummer.AxisChart
