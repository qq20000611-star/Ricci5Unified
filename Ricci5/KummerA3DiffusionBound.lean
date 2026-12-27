import Ricci5.KummerA3Diffusion

/-! # Control of the factor −2c in the very same axial Hölder boxes -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Fibre
open Ricci5.PeriodMoments
variable {s : Slab} {b : Box} {C D α : ℝ}

theorem time_gap (b : Box) (x y : AxialPoint) :
    |b.t x-b.t y| ≤ b.L^2 * dist x y ^ 2 := by
  have h : Real.sqrt |x.t-y.t| ≤ dist x y :=
    le_add_of_nonneg_left (abs_nonneg _)
  rw [Box.t,Box.t,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (pow_le_pow_left₀ b.pos.le b.regular _)
    ((Real.sq_sqrt (abs_nonneg _)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h _)) (abs_nonneg _) (sq_nonneg _)

namespace Diffusion
variable (d : Diffusion s b C D)
include d

theorem small {x y : AxialPoint} (h : x ∈ b.domain) (k : y ∈ b.domain) :
    |s.c (b.t x)-s.c (b.t y)| ≤ C*D*dist x y^2 := by
  have := d.size
  have := d.budget
  have p := b.pos.trans_le b.regular
  calc
    _ ≤ _ := d.lip (d.contains _ h) (d.contains _ k)
    _ ≤ C*(D/b.L^2)*(b.L^2 * dist x y ^ 2) :=
      mul_le_mul_of_nonneg_left (time_gap b x y) (by positivity)
    _ = _ := by field_simp

theorem estimate (hal : α ∈ Ioo (0:ℝ) 1) :
    BoxBound b.domain α (fun x => -(2*s.c (b.t x))) (4*C+2*C*D) := by
  have p := d.size
  have q := d.budget
  have size (x) (hx : x ∈ b.domain) : ‖-(2*s.c (b.t x))‖ ≤ 2*C := by
    rw [norm_neg,Real.norm_of_nonneg (mul_nonneg zero_le_two (d.upper _ (d.contains x hx)).1.le)]
    linarith [(d.upper _ (d.contains x hx)).2]
  refine ⟨fun x hx => (size x hx).trans (by nlinarith),?_⟩
  intro x hx y hy
  rcases le_total 1 (dist x y) with u|u
  · refine (norm_sub_le _ _).trans ((add_le_add (size _ hx) (size _ hy)).trans ?_)
    exact (show 2*C+2*C ≤ 4*C+2*C*D by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow u hal.1.le))
  by_cases e : x=y
  · subst y
    rw [sub_self,norm_zero]
    positivity
  have le : dist x y^2 ≤ dist x y^α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr e) u
      (show α ≤ ((2:ℕ):ℝ) by norm_num; linarith [hal.2])
  rw [neg_sub_neg,←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos zero_lt_two,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left ((d.small hx hy).trans
    (mul_le_mul_of_nonneg_left le (by positivity))) zero_le_two).trans (by
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Diffusion

end Fibre

end Ricci5.Kummer.MovingCap
