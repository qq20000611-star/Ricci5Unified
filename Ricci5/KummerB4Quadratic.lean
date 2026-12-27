import Ricci5.KummerB4Linear

/-! # Exact homogeneity of the gradient remainder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (a : Frame V ι) (r : Sharp V) (T : Tri V ℝ) (s : ℝ)

theorem christ_scale (x y : V) : christ r (s • T) x y = s • christ r T x y := by
  have e : koszul (s • T) x y = s • koszul T x y := by
    ext z
    simp only [koszul_apply,smul_apply,smul_eq_mul]; ring
  rw [christ_apply,e,map_smul,christ_apply]

theorem changeD_zero (t x y : V) :
    changeD r T 0 t x y = -r (T t (christ r T x y)) := by
  have e : koszul (0 : Tri V ℝ) x y = 0 := by ext; simp [koszul_apply]
  simp [changeD,koszulL,e]

theorem changeD_scale (t x y : V) :
    changeD r (s • T) 0 t x y = (s^2) • changeD r T 0 t x y := by
  simp only [changeD_zero,smul_apply,christ_scale,map_smul]
  module

theorem vectorCov_scale (x : V) :
    vectorCov a r (s • T) 0 x = (s^2) • vectorCov a r T 0 x := by
  simp only [vectorCov,Frame.trace,changeD_scale,christ_scale,derivInv_apply,
    smul_apply,map_smul,←smul_neg,←Finset.smul_sum]
  module

theorem curve_scale (x y z : V) :
    curve (christ r (s • T)) (changeD r (s • T) 0) x y z =
    (s^2) • curve (christ r T) (changeD r T 0) x y z := by
  simp only [curve_apply,changeD_scale,christ_scale,map_smul]
  module

theorem terms_scale (M : Form V) (x y : V) :
    terms a M r (s • T) 0 x y = s^2 * terms a M r T 0 x y := by
  simp only [terms,vectorCov_scale,Frame.tr,curve_scale,map_smul,smul_apply,
    Frame.trace,christ_scale,←Finset.smul_sum,smul_eq_mul,←Finset.mul_sum]
  ring

theorem quadratic_scale (M : Form V) (x y : V) :
    quadratic a (s • T) M r x y = s^2 * quadratic a T M r x y := by
  rw [quadratic,quadratic,terms_scale,terms_scale]; ring

end Ricci5.Kummer.Residual
