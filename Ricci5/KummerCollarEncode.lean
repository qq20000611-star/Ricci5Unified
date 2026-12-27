import Ricci5.KummerCollarOverlap
import Ricci5.KummerConeTriple

/-! # Recovering the two possible regular sheets of a cap point -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

open Kummer.EHBolt
variable {i d : Bool}

omit [FlatShape] in
theorem to_pair (m : lead d x ≠ 0) :
    flatPair d (encodeFlat d x).1 (lead d x) = x := by
  cases d <;> simp [lead,encodeFlat,flatPair,other] at m ⊢ <;> field_simp

omit [FlatShape] in
theorem pair_inversion (d : Bool) (a b : ℂ) :
    flatPair d a (-b) = -flatPair d a b := by cases d <;> simp [flatPair]

omit [FlatShape] in
theorem sheets (m : lead d x ≠ 0) (k : lead d y ≠ 0) (e : encodeFlat d x = encodeFlat d y) :
    x = y ∨ x = -y := by
  have a : lead d x ^ 2 = lead d y ^ 2 := congrArg Prod.snd e
  rw [←to_pair m,e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with j|j
  · left; rw [j,to_pair k]
  right; rw [j,pair_inversion,to_pair k]

theorem base_lead (d : Bool) (m : p.2 ≠ 0) : lead d (capLift d p.2 p) ≠ 0 := by
  rw [capLift,lead_flatPair,localRoot_center m]
  exact root_ne_zero m

omit [FlatShape] in
theorem normal (m : lead d x ≠ 0) : (encodeFlat d x).2 ≠ 0 := pow_ne_zero 2 m

theorem lift_inverse (d : Bool) (m : p.2 ≠ 0) (y : C2) :
    fderiv ℝ (encodeFlat d) (capLift d p.2 p) (fderiv ℝ (capLift d p.2) p y) = y := by
  have eq := (lift_encode_germ d m m).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (((encode_analytic d (base_lead d m)).restrict_scalars ℝ).differentiableAt
    (by norm_num)) (((capLift_analytic d m).restrict_scalars ℝ).differentiableAt (by norm_num)),
    fderiv_id] at eq
  exact DFunLike.congr_fun eq y

end Ricci5.Collar
