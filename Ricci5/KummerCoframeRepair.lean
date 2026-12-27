import Ricci5.KummerCoframePull
import Ricci5.KummerB4SmoothVelocity

/-! # A shear supported in the missing axial derivative -/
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

def adjust (A : Space X → Lin W X) (δ : ℝ → W) (p : Space X) :=
  shear (A p (δ (q p)))
def back (A : Space X → Lin W X) (δ : ℝ → W) (p : Space X) :=
  shear (-A p (δ (q p)))

structure Correction (A : Space X → Lin W X) (δ : ℝ → W) (p : Space X) : Prop where
  coefficient : ContDiffAt ℝ 2 A p
  phase : ContDiffAt ℝ 1 δ (q p)
  exactValue : δ (q p) = 0
  exactRate : fderiv ℝ δ (q p) = 0

theorem shear_smooth {n : WithTop ℕ∞} {B : Space X → X} (k : ContDiffAt ℝ n B p) :
    ContDiffAt ℝ n (fun v => shear (B v)) p :=
  by unfold shear; fun_prop

theorem right (A : Space X → Lin W X) (δ : ℝ → W) (t x : Space X) :
    adjust A δ t (back A δ t x) = x := by
  rw [adjust,back,shear_comp,add_neg_cancel,shear_zero]
  rfl

variable (a : ContDiffAt ℝ 2 A p) (b : ContDiffAt ℝ 1 δ (q p))
include a b

theorem shift : ContDiffAt ℝ 1 (fun t => A t (δ (q t))) p :=
  (a.of_le (by norm_num)).clm_apply (b.comp _ (q (X:=X)).contDiff.contDiffAt)

theorem smooth_adjust : ContDiffAt ℝ 1 (adjust A δ) p := shear_smooth (shift a b)

theorem smooth_back : ContDiffAt ℝ 1 (back A δ) p := shear_smooth (shift a b).neg

theorem adjustment (x y : Space X) :
    fderiv ℝ (adjust A δ) p x y = q y • up
      ((fderiv ℝ A p x) (δ (q p)) + A p (q x • deriv δ (q p))) := by
  have v := line ((smooth_adjust a b).differentiableAt one_ne_zero) x
  have r := (b.differentiableAt one_ne_zero).hasDerivAt
  have s := line (a.differentiableAt (by norm_num)) x
  have t : HasDerivAt (fun t => q (ray p x t)) (q x) 0 :=
    (q (X:=X)).hasFDerivAt.comp_hasDerivAt 0 (ray_diff p x)
  have j := r.scomp_of_eq 0 t (by rw [ray_zero])
  have l := s.clm_apply j
  simp only [Function.comp_apply,ray_zero] at l
  have e := ((up (X:=X)).hasFDerivAt.comp_hasDerivAt 0 l).const_smul (q y)
  exact (evald v y).unique (e.const_add y)

end Ricci5.Coframe
