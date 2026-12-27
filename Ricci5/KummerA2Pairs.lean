import Ricci5.KummerA2Mean

/-! # Parabolic pairs, clipped boxes and the time mean value estimate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Near (z y : Y) (h : ℝ) : Prop where
  space : ‖y.2 - z.2‖ ≤ h
  time : |y.1 - z.1| ≤ h^2

def box (T : ℝ) (z : Y) (h : ℝ) := {y ∈ slab T | Near z y h}

variable {F G : Field} {z y w : Y} {h k C : ℝ}

theorem Near.nn (j : Near z y h) : 0 ≤ h := (norm_nonneg _).trans j.space
theorem Near.refl (z : Y) (p : 0 ≤ h) : Near z z h :=
  ⟨by simpa,by simp [sq_nonneg]⟩
theorem Near.symm (j : Near z y h) : Near y z h :=
  ⟨(norm_sub_rev _ _).trans_le j.space,(abs_sub_comm _ _).trans_le j.time⟩
theorem Near.mono (j : Near z y h) (f : h ≤ k) : Near z y k :=
  ⟨j.space.trans f,j.time.trans (pow_le_pow_left₀ j.nn f _)⟩

theorem Near.join (j : Near z y h) (l : Near y w k) : Near z w (h+k) := by
  constructor
  · have q := dist_triangle w.2 y.2 z.2
    simp only [dist_eq_norm] at q
    exact q.trans ((add_le_add l.space j.space).trans_eq (add_comm _ _))
  · exact (abs_sub_le _ y.1 _).trans ((add_le_add l.time j.time).trans
      (by nlinarith [mul_nonneg j.nn l.nn]))

theorem Along.temporal (a : Along none F G) (x : E) (t : ℝ) :
    HasDerivAt (fun s => F (s,x)) (G (t,x)) t := by
  simpa only [time_line,zero_add] using! a.at_line (0,x) t

theorem time_mean (a : Along none F G) (c : 0 ≤ C) (j : |y.1-z.1| ≤ h^2)
    (e : y.2 = z.2) (b : ∀ t, |G (t,z.2)| ≤ C) : |F y - F z| ≤ C*h^2 := by
  have d := (real_segment (a.temporal z.2) (u:=z.1) (v:=y.1) (fun r _ => b r)).trans
    (mul_le_mul_of_nonneg_left j c)
  rw [←e,Prod.mk.eta,e,Prod.mk.eta] at d
  exact d

end Ricci5.Kummer.AxisHeat
