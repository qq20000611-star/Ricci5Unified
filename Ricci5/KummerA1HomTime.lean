import Ricci5.KummerA1HomPairs

/-! # Critical parabolic time seminorm for homogeneous profiles of degree below two -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

theorem Short.mono {M : ℝ} (t : Short d F z y h c) (u : 0 < h) (e : c ≤ M) :
    |F y-F z| ≤ M * h^d :=
  LE.le.trans t (mul_le_mul_of_nonneg_right e (by positivity))

theorem Hom.time (f : Hom d F) (l : 0 < d) (s : d ≤ 2) :
    ∃ C, 0 < C ∧ Tick past F d C := by
  obtain ⟨C,c,b⟩ := f.far l
  have t : Hom (d-2) (Dt F) := by simpa [cost] using f.deriv none
  obtain ⟨M,m,g⟩ := t.size
  refine ⟨C+M,by positivity,fun z e y v h k j w => ?_⟩
  rcases le_total (width z) h with u|u
  · exact (b _ e _ v _ k (by linarith) (width_pair e v j u)).mono k (by linarith)
  rcases le_total (width y) h with r|r
  · exact (b _ e _ v _ k (width_pair v e j.symm r) (by linarith)).mono k (by linarith)
  have a := f.smooth.time past_convex e v w (C:=M*h^(d-2)) fun _ q =>
    (g _ (path_in past_convex e v q)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos k (width_path e v u r k q) (by linarith)) m.le)
  have n : M*h^(d-2)*h^2 = M*h^d := by
    rw [mul_assoc,←Real.rpow_two,←Real.rpow_add k,sub_add_cancel]
  exact (a.trans (mul_le_mul_of_nonneg_left j.time (by positivity))).trans
    (n.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

end Sharp

end Ricci5.Kummer.AxisChart
