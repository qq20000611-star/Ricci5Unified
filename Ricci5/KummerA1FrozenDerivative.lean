import Ricci5.KummerA1Frozen

/-! # Control of the frozen gradient on the full normal comparison segment -/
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


theorem axis_near_back (e : y ∈ back z) : Near (axis z) y (8*rad z) :=
  ((near_proj z).join e.1).mono (by linarith [rad_nn z])

theorem axis_near_path (e : y ∈ back z) {t : ℝ} (l : t ∈ Icc (0:ℝ) 1) :
    Near (axis z) (path (axis y) y t) (8*rad z) := by
  have s : Near (axis y) (path (axis y) y t) (rad y) :=
    ⟨path_norm _ _ l,by rw [path_time (axis y) y t rfl,sub_self,abs_zero]; exact sq_nonneg _⟩
  exact ((((near_proj z).join e.1).join (near_proj y).symm).join s).mono
    (by linarith [back_rad e,rad_nn z])

theorem GaugeJet.frozen_grad (h : GaugeJet (cyl S T L) Z A W)
    (f : Reg (cyl S T L) a 1 (W i.succ)) :
    ∃ C, 0 < C ∧ ∀ z ∈ cyl S T L, 0 < rad z →
      ∀ y ∈ cyl S T L, Near (axis z) y (8*rad z) →
      ∀ b, |X b (remainder W (W₁ Z A) i z) y| ≤ C * rad z^a := by
  obtain ⟨C,c,u⟩ := osc_family fun b => (f.dx b).h
  refine ⟨C*8^a,by positivity,fun z g r y v l b => ?_⟩
  rw [h.derivative f.smooth g v, mul_assoc,←Real.mul_rpow (by norm_num) r.le]
  exact u b (axis_in g) v (mul_pos (by norm_num) r) l

theorem GaugeJet.vanish (h : GaugeJet (cyl S T L) Z A W) (i : N) (z : Y) :
    Vanish (cyl S T L) (remainder W (W₁ Z A) i z) := by
  intro y e
  have w (j : N) := sp_normal y (Fin.succ_ne_zero j)
  simp [remainder,h.normal _ e,frozen,w]

end Ricci5.Kummer.AxisChart
