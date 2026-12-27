import Ricci5.KummerA1ScaleAlgebra

/-! # Integrating orders of vanishing along normal segments -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



def Vanish (D : Set Y) (F : Scalar) := ∀ z ∈ D, F (axis z) = 0

abbrev Decay (D : Set Y) (q : ℝ) (F : Scalar) := Major D (fun z => rad z ^ q) F

theorem Decay.b (f : Decay D q F) (e : 0 ≤ q) : AtScale D q F := by
  obtain ⟨C,c,b⟩ := f
  refine ⟨C*2^q,by positivity,fun z g x m => ?_⟩
  apply (b _ (g.inside m)).trans
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (rad_nn _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad_nn _) (back_rad m) e) c.le

theorem B.decay (f : B D F) : Decay D 0 F := by
  obtain ⟨C,c,b⟩ := f
  exact ⟨C,c,fun z m => by simpa using b z m⟩

theorem Vanish.frac (v : Vanish (cyl S T R) F) (f : H (cyl S T R) a F) :
    Decay (cyl S T R) a F := by
  obtain ⟨C,c,b⟩ := f
  refine ⟨C,c,fun z e => ?_⟩
  rcases (rad_nn z).eq_or_lt with l|l
  · have n : z = axis z := Prod.ext rfl (sub_eq_zero.mp (norm_eq_zero.mp l.symm))
    rw [show F z = 0 from (congrArg F n).trans (v z e),abs_zero]
    exact mul_nonneg c.le (Real.rpow_nonneg (rad_nn _) _)
  simpa only [v z e,sub_zero] using b (axis_in e) e l (near_proj z)

theorem path_rad (z : Y) {u : ℝ} (e : u ∈ Icc (0:ℝ) 1) :
    rad (path (axis z) z u) ≤ rad z := by
  have h := rad_shift (axis z) (path (axis z) z u)
  rw [rad_proj,zero_add] at h
  exact h.trans (path_norm _ _ e)

theorem Vanish.integrate (v : Vanish (cyl S T R) F) (f : Smooth (cyl S T R) F)
    (e : 0 ≤ q) (g : ∀ i, Decay (cyl S T R) q (X i F)) : Decay (cyl S T R) (q+1) F := by
  obtain ⟨C,c,b⟩ := Major.family (fun z _ => Real.rpow_nonneg (rad_nn z) q) g
  refine ⟨5*C,by positivity,fun z l => ?_⟩
  have h := f.space (cyl_convex _ _ _) (axis_in l) l rfl (C:=C*rad z^q)
    (fun _ t i => (b i _ (path_in (cyl_convex _ _ _) (axis_in l) l t)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad_nn _) (path_rad z t) e) c.le))
  rw [v z l,sub_zero,normal_gap] at h
  change |F z| ≤ 5*C*rad z^(q+1)
  rw [Real.rpow_add_of_nonneg (rad_nn z) e zero_le_one,Real.rpow_one]
  exact h.trans_eq (by ring)

theorem Vanish.linear (v : Vanish (cyl S T R) F) (f : Reg (cyl S T R) a (k+1) F) :
    Decay (cyl S T R) 1 F := by
  simpa only [zero_add] using v.integrate f.smooth le_rfl (fun i => (f.dx i).b.decay)

end Ricci5.Kummer.AxisChart
