import Ricci5.KummerA5Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # One-dimensional derivatives of a lifted Gaussian at arbitrary heat speed -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def ratio (p : Params) (j : ℕ) (h x : ℝ) :=
  iteratedDeriv j (gaussian p.a h) x / gaussian p.a h x

theorem gaussian_pos (p : Params) {h : ℝ} (d : 0 < h) (x : ℝ) :
    0 < gaussian p.a h x := by
  have := p.speed
  unfold gaussian
  positivity

theorem axial_jet (j : ℕ) (y : AxisHeat.Y) :
    iteratedDeriv j (fun t => K (line y (dir (some 0)) t)) =
      fun t => jet K (sp j) (line y (dir (some 0)) t) := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    exact (pd_diff (bandK.all (sp j)).smooth (some 0) y t).deriv

theorem axial_factor (p : Params) {b : ℝ} (d : 0 < b) (y : AxisHeat.Y)
    (q : 0 < y.1) (t : ℝ) :
    K (line y (dir (some 0)) t) =
      K y / gaussian p.a (b^2/p.a*y.1) (b * coord y.2 0) *
        gaussian p.a (b^2/p.a*y.1) (b * (coord y.2 0 + t)) := by
  have a := p.speed
  have v := gaussian_pos p (show 0 < b^2/p.a*y.1 by positivity) (b * coord y.2 0)
  have h : p.a * (b^2/p.a*y.1) = b^2*y.1 := by field_simp
  rw [div_mul_eq_mul_div,eq_div_iff v.ne',space_line,K,heat_apply,heat_apply]
  simp only [gaussian,h,AxisHeat.gaussian,argument,coord,norm_add_sq_real,
    real_inner_smul_right,inner_e,norm_smul,norm_e,Real.norm_eq_abs,mul_one,sq_abs]
  rw [←mul_div_assoc,←mul_div_assoc,mul_assoc _ (Real.exp _) (Real.exp _),
    mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add,←Real.exp_add]
  congr 3
  field_simp
  ring

theorem axial_gaussian (p : Params) {b : ℝ} (d : 0 < b) (y : AxisHeat.Y) (j : ℕ) :
    jet K (sp j) y =
      b^j * K y * ratio p j (b^2/p.a*y.1) (b * coord y.2 0) := by
  by_cases q : 0 < y.1
  · have h : ContDiff ℝ j (gaussian p.a (b^2/p.a*y.1)) := by unfold gaussian; fun_prop
    have z := congrFun (axial_jet j y) 0
    rw [line_zero] at z
    rw [←z,funext (axial_factor p d y q),iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_add j (fun x => gaussian p.a (b^2/p.a*y.1) (b*x)),
      iteratedDeriv_comp_const_mul h b]
    simp only [add_zero,ratio]
    ring
  have s := fun (w : y.1 ∈ AxisHeat.window) => q (window_pos w)
  rw [(bandK.all (sp j)).supported y s,bandK.supported y s,mul_zero,zero_mul]

end Ricci5.Kummer.Terminal
