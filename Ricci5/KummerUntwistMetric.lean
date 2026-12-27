import Ricci5.KummerUntwistWindow

/-! # Cancellation of the angular twist in the limiting metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Untwist

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder
open Twisted (Rotation wind unwind)
open BaseMetric (lateral height)
open Outer (off)
variable [FlatShape] {P : Rotation} {x y : E} {z : Y} {j : J} {r t M T : ℝ} {b : Bool}
  {U W : J → Field} {q : C2} {f : C2 → C2}

variable (h : Mark.Band P.1)
include h

omit h [FlatShape] in
theorem radial (x : E) : flatNorm (lateral x) = ‖off x‖^2 :=
  (Outside.norm (lateral x) (height x)).symm.trans (by rw [BaseMetric.split])

theorem radius (x : E) : ‖off (extend (wind P) x)‖ = ‖off x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [←radial,←radial,extend,lateral,flat.symm_apply_apply]
  exact (Twisted.stable h _).2

theorem pull (a : 0 < ‖off x‖) :
    assign (fderiv ℝ (extend (wind P)) x) (Twisted.shape (P,0,0) (extend (wind P) x)) =
      Horizon.standard := by
  have k : 0 < flatNorm (lateral x) := (radial x).symm ▸ sq_pos_of_pos a
  unfold lateral at k
  rw [differential ((forward h _).differentiableAt (by simp))]
  funext j
  change value (Twisted.shape (P,0,0) (extend (wind P) x))
    (lift _ (e j.val.1)) (lift _ (e j.val.2)) = Horizon.standard j
  rw [lifted,lifted,Twisted.shape,
    BaseMetric.value_stack (Twisted.symmetric _ _ _)]
  simp only [extend,lateral,height,flat.symm_apply_apply,zero_add,zero_pow
    (by norm_num : 2 ≠ 0),zero_mul,Twisted.apply_shell,(Twisted.inverse h ((flat.symm x).1)).1,
    Twisted.cone_zero k,inverse h]
  exact (BaseMetric.value_stack Mark.euclid_symm (e j.1.1) (e j.1.2)).symm.trans
    ((value_e _ _ _).trans (congrArg _ (key_of j)))

end Ricci5.Untwist
