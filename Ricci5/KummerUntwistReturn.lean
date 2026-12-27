import Ricci5.KummerUntwistDomain

/-! # The flat uniqueness theorem detects every original tensor component -/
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

theorem return_zero (a : z ∈ Pipe.area b T)
    (d : ∀ j y, y ∈ Pipe.area b T → field P U j y = 0) (j : J) : U j z = 0 := by
  obtain ⟨y,m,rfl⟩ := onto h a
  let r := change h y.2
  have e : assign (jacobian P y.2) (live U (map P y)) = 0 := funext fun i => d i y m
  have k : (jacobian P y.2).comp r.L.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by
    change (fderiv ℝ r.φ y.2).comp _ = _
    rw [←r.jac]
    exact ContinuousLinearMap.ext (fun x => r.L.apply_symm_apply x)
  have u := congrArg (assign r.L.symm.toContinuousLinearMap) e
  rw [←assign_comp,k,assign_id,map_zero] at u
  exact congrFun u j

theorem growth (a : 0 ≤ M)
    (d : ∀ z ∈ Pipe.area b T, ∀ j, |U j z| ≤ M/‖off z.2‖) (j : J) :
    ∃ C ≥ 0, ∀ z ∈ Pipe.area b T, |field P U j z| ≤ C/‖off z.2‖ := by
  obtain ⟨C,k,m⟩ := bound h j
  refine ⟨C*M,mul_nonneg k a,fun z l => ?_⟩
  have u : ‖live U (map P z)‖ ≤ M/‖off (map P z).2‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      rw [Real.norm_eq_abs]; exact d _ (maps h l) i
  have v := (m z.2 _).trans (mul_le_mul_of_nonneg_left u k)
  change _ ≤ C * (M/‖off (extend (wind P) z.2)‖) at v
  rwa [radius h,←mul_div_assoc] at v

end Ricci5.Untwist
