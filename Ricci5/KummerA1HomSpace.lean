import Ricci5.KummerA1HomTime

/-! # Mixed space-time Hölder control for homogeneous degree α -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

theorem Hom.dx (f : Hom d F) (i : Ix) : Hom (d-1) (X i F) := by
  simpa only [cost,Nat.cast_one] using f.deriv (some i)

theorem Hom.spatial (f : Hom a F) (p : Fraction a) :
    ∃ C, 0 < C ∧ ∀ z ∈ past, ∀ y ∈ past, ∀ h, 0 < h → Near z y h → y.1 = z.1 →
      |F y-F z| ≤ C*h^a := by
  obtain ⟨C,c,b⟩ := f.far p.pos
  obtain ⟨M,m,g⟩ := Major.family (fun z (e : z ∈ past) =>
    Real.rpow_nonneg (width_pos e).le (a-1)) (fun i => (f.dx i).size)
  refine ⟨C+5*M,by positivity,fun z e y v h k j t => ?_⟩
  rcases le_total (width z) h with u|u
  · exact (b _ e _ v _ k (by linarith) (width_pair e v j u)).mono k (by linarith)
  have r : h ≤ width y := by rwa [show width y=width z by rw [width,width,t]]
  have l := f.smooth.space past_convex e v t (C:=M*h^(a-1)) fun _ q i =>
    (g i _ (path_in past_convex e v q)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos k (width_path e v u r k q) (by linarith [p.lt])) m.le)
  have n : 5*(M*h^(a-1))*h = 5*M*h^a := by
    rw [←mul_assoc 5 M, mul_assoc (5*M), ←Real.rpow_add_one k.ne', sub_add_cancel]
  exact (l.trans (mul_le_mul_of_nonneg_left j.space (by positivity))).trans
    (n.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

theorem Hom.holder (f : Hom a F) (p : Fraction a) : H past a F := by
  obtain ⟨M,m,t⟩ := f.time p.pos (by linarith [p.lt])
  obtain ⟨C,c,s⟩ := f.spatial p
  refine ⟨C+M,by positivity,fun z e y v h k l => ?_⟩
  have u : (y.1,z.2) ∈ past := v
  apply (abs_sub_le _ (F (y.1,z.2)) _).trans
  rw [add_mul]
  exact add_le_add (s _ u _ v h k ⟨l.space,by simp [sq_nonneg]⟩ rfl)
    (t e u k ⟨by simpa using k.le,l.time⟩ rfl)

end Sharp

end Ricci5.Kummer.AxisChart
