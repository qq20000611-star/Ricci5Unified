import Ricci5.KummerCoframeRepair

/-! # Antisymmetrization removes the low-regularity derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Space X → Lin W X} {δ : ℝ → W} {p : Space X} {F : Space X → Space X}
  {g h : Space X → Form (Space X)}

def reduced (A : Space X → Lin W X) (δ : ℝ → W) (x y p : Space X) : Lin W (Space X) :=
  q y • up.comp (fderiv ℝ A p (adjust A δ p x)) -
  q x • up.comp (fderiv ℝ A p (adjust A δ p y))

theorem cancellation (a : ContDiffAt ℝ 2 A p) (b : ContDiffAt ℝ 1 δ (q p)) (x y : Space X) :
    bracket (adjust A δ) p x y = reduced A δ x y p (δ (q p)) := by
  have h (w : Space X) : q (adjust A δ p w) = q w := q_shear _ _
  rw [bracket,adjustment a b,adjustment a b,h,h]
  simp only [reduced,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,smul_add]
  rw [smul_comm (q x) (q y) (up (A p (deriv δ (q p))))]
  abel

namespace Correction
variable (k : Correction A δ p)
include k

theorem flat : fderiv ℝ (adjust A δ) p = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  simp only [adjustment k.coefficient k.phase,k.exactValue,←fderiv_apply_one_eq_deriv,
    k.exactRate,zero_apply,smul_zero,map_zero,add_zero]

theorem reduced_smooth (x y : Space X) : ContDiffAt ℝ 1 (reduced A δ x y) p := by
  have a := k.coefficient.fderiv_right (m:=1) (by norm_num)
  have b := smooth_adjust k.coefficient k.phase
  have c (v : Space X) : ContDiffAt ℝ 1
      (fun t => up.comp (fderiv ℝ A t (adjust A δ t v))) p :=
    contDiffAt_const.clm_comp (a.clm_apply (b.clm_apply contDiffAt_const))
  exact ((c x).const_smul (q y)).sub ((c y).const_smul (q x))

end Correction

end Ricci5.Coframe
