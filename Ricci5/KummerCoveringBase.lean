import Ricci5.KummerCoveringUnit
import Ricci5.KummerCoveringLength
import Ricci5.KummerCoveringStationary

/-! # Uniform negativity for positive normalized area -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open Kummer.PeriodFrame
open ALE (Spin)
open AxialFamily (patch fits)
variable {v w : Spin} {x y : C2} {r s : ℝ}
open Still (stop)
open Shelter (base modelAt)
variable [FlatShape] {d : Bool} {b η : ℝ}

open Kummer.Residual (bundle_apply)

theorem base_matches (p : 0 < r) (v : Spin) (x : C2) :
    Magnify.Matches r 1 (base 1) (base (r^2)) v x := by
  refine ⟨p,Eventually.of_forall fun z => ?_,Eventually.of_forall fun z w => ?_⟩
  · simp only [base,one_smul,one_mul,Twisted.resize p,
      mul_div_cancel_left₀ _ (sq_pos_of_pos p).ne']
  simp only [base,one_smul,Shelter.lift,bundle_apply,one_mul,Mark.cover_scaled p,smul_neg]

theorem base_dilated (p : 0 < r) (h : Mark.Band v) (k : 0 < flatNorm x) :
    price (base 1) (shellRadius 1) (stop v) x 0 =
      r * price (base (r^2)) (shellRadius (r^2)) (stop v) (r • x) 0 := by
  have a : Magnify.Related r 1 (stop v) (stop v) := by
    constructor <;> simp [stop,Pencil.Stroke.value,Pencil.Stroke.slope,Pencil.Stroke.bend,
      Pencil.Stroke.speed]
  have i : 0 < flatNorm (r • x) := by rw [Annular.flatNorm_scale]; positivity
  refine scale_price (base_matches p _ _) a (Shelter.sound h k _).regular
    (Shelter.sound h i _).regular (shell_regular k v) (shell_regular i v) ?_ _
  refine Eventually.of_forall fun z => ?_
  simpa only [mul_one,one_smul] using (shell_scale p 1 z.1 z.2).symm

theorem unit_sign : CoreSign := fun h e d x => stationary h e d x

theorem positive_drop (h : Mark.Band v) (l : magnitude v = (1:ℝ)^2)
    (k : 0 < flatNorm x) (p : 0 < b) :
    shellRadius b (v,x) * price (base b) (shellRadius b) (stop v) x 0 ≤ -3 := by
  obtain ⟨r,g,rfl⟩ : ∃ r : ℝ, 0 < r ∧ r^2 = b :=
    ⟨Real.sqrt b,Real.sqrt_pos.mpr p,Real.sq_sqrt p.le⟩
  obtain ⟨y,rfl⟩ : ∃ y : C2, r • y = x := ⟨r⁻¹ • x,smul_inv_smul₀ g.ne' x⟩
  rw [Annular.flatNorm_scale] at k
  have m := pos_of_mul_pos_right k (sq_nonneg r)
  have i := unit_drop unit_sign h l m
  rw [base_dilated g h m,←mul_assoc,mul_comm _ r] at i
  have e := shell_scale g 1 v y
  rw [mul_one] at e
  rwa [e]

end Ricci5.Covering
