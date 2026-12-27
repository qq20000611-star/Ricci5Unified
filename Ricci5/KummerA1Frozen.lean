import Ricci5.KummerA1GaugeScales

/-! # Freezing the normal part of the first gauge jet -/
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


def frozen (M : MF N) (i : N) (z y : Y) : ℝ := ∑ j : N, M i j z * sp j.succ y

def remainder (W : VF Ix) (M : MF N) (i : N) (z : Y) := W i.succ - frozen M i z

theorem smooth_sp (D : Set Y) (b : Ix) : Smooth D (sp b) :=
  fun _ _ => (sp_smooth b).contDiffAt

theorem smooth_frozen (D : Set Y) (M : MF N) (i : N) (z : Y) : Smooth D (frozen M i z) :=
  smooth_sum (A:=fun j : N => fun y => M i j z * sp j.succ y) Finset.univ
    (fun j _ => (Smooth.const D _).mul (smooth_sp D j.succ))

theorem frozen_dx (M : MF N) (i : N) (z y : Y) (b : Ix) :
    X b (frozen M i z) y = ∑ j : N, M i j z * unit (some b) j.succ := by
  unfold frozen X
  rw [pd_sum (A:=fun j : N => fun y => M i j z * sp j.succ y) Finset.univ
    (fun j _ => (Smooth.const univ _).mul (smooth_sp univ j.succ)) _ (mem_univ y)]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [(smooth_sp univ j.succ).pscale _ _ (mem_univ y),pd_sp])

theorem GaugeJet.linear (h : GaugeJet (cyl S T L) Z A W)
    (f : Smooth (cyl S T L) (W i.succ)) (e : z ∈ cyl S T L) (y : Y) (b : Ix) :
    X b (frozen (W₁ Z A) i z) y = X b (W i.succ) (axis z) := by
  rw [frozen_dx]
  cases b using Fin.cases with
  | zero =>
    have v : Vanish (cyl S T L) (W i.succ) := fun _ u => h.normal _ u i
    exact (by simp [unit,eq_comm (a:=(0:Ix))] : ∑ j : N, W₁ Z A i j z * unit (some 0) j.succ = 0).trans
      (v.tangent f (Or.inl rfl) z e).symm
  | succ j => simp [unit,h.slope z e i j]

theorem GaugeJet.derivative (h : GaugeJet (cyl S T L) Z A W)
    (f : Smooth (cyl S T L) (W i.succ)) (e : z ∈ cyl S T L)
    (u : y ∈ cyl S T L) (b : Ix) :
    X b (remainder W (W₁ Z A) i z) y = X b (W i.succ) y - X b (W i.succ) (axis z) := by
  exact (f.psub (smooth_frozen _ _ _ _) (some b) u).trans
    (congrArg (X b (W i.succ) y - ·) (h.linear f e y b))

end Ricci5.Kummer.AxisChart
