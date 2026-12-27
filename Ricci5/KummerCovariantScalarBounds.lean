import Ricci5.KummerCovariantScalarSlopes

/-! # Quadratic and dual estimates from metric unit-vector tests -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CovariantScalar

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
   {ι : Type*} [Fintype ι] {g F H : X → Form X} {B : X → Sharp X}
   {x y z : X} {f : X → ℝ} {r t : ℝ} {A : Form X} {R : Sharp X} {V : Jet X}
   {a : Frame X ι}

def Small (G A : Form X) (M : ℝ) : Prop :=
  ∀ ⦃x y : X⦄, G x x ≤ 1 → G y y ≤ 1 → |A x y| ≤ M

variable {M : ℝ} (m : V.Metric R) (h : Small V.val A M)
include m h
omit [FiniteDimensional ℝ X]

theorem diagonal (x : X) : |A x x| ≤ M*V.val x x := by
  by_cases l : x = 0
  · simp [l]
  let c := (Real.sqrt (V.val x x))⁻¹
  have p : c*c * V.val x x = 1 := by
    rw [←pow_two,show c=(Real.sqrt (V.val x x))⁻¹ from rfl,inv_pow,
      Real.sq_sqrt (m.positive x l).le,inv_mul_cancel₀ (m.positive x l).ne']
  have u : V.val (c • x) (c • x) ≤ 1 := by simpa [smul_eq_mul,mul_assoc] using p.le
  have b := h u u
  simp only [map_smul,smul_apply,smul_eq_mul,←mul_assoc,abs_mul,
    abs_of_nonneg (mul_self_nonneg c)] at b
  calc
    _ = (c*c * |A x x|) * V.val x x := by rw [mul_right_comm,p,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right b (m.positive x l).le

theorem mixed {e : X} (k : V.val e e ≤ 1) : A e (R (A e)) ≤ M^2 := by
  let y := R (A e)
  by_cases l : y = 0
  · change A e y ≤ _
    rw [l,map_zero]; positivity
  have a : V.val y y = A e y := by unfold y; rw [m.right]
  have p := m.positive y l
  let c := (Real.sqrt (V.val y y))⁻¹
  have u : V.val (c • y) (c • y) ≤ 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul,←mul_assoc,←pow_two]
    rw [show c = _ from rfl,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have b := (le_abs_self _).trans (h k u)
  rw [map_smul,smul_eq_mul,←a] at b
  have v : Real.sqrt (V.val y y) ≤ M := by
    refine le_trans (le_of_eq ?_) b
    unfold c
    rw [inv_mul_eq_div,eq_div_iff (Real.sqrt_pos.mpr p).ne',←pow_two,Real.sq_sqrt p.le]
  rw [←show V.val y y = A e (R (A e)) from a,←Real.sq_sqrt p.le]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) v 2

end Ricci5.CovariantScalar
