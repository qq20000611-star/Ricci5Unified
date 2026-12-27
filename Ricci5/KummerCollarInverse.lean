import Ricci5.KummerCollarEncode

/-! # The inverse differential and its choice of sign -/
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
theorem negative (d : Bool) (x : C2) : encodeFlat d (-x) = encodeFlat d x := by
  cases d <;> simp [encodeFlat,lead,other]

omit [FlatShape] in
theorem lead_minus (d : Bool) (x : C2) : lead d (-x) = -lead d x := by
  cases d <;> rfl

theorem negative_d (m : lead d x ≠ 0) (v : C2) :
    fderiv ℝ (encodeFlat d) (-x) (-v) = fderiv ℝ (encodeFlat d) x v := by
  have k : lead d (-x) ≠ 0 := by rw [lead_minus]; exact neg_ne_zero.mpr m
  have a := ((encode_analytic d k).restrict_scalars ℝ).differentiableAt (by norm_num)
  have b := ((encode_analytic d m).restrict_scalars ℝ).differentiableAt (by norm_num)
  have n := (hasFDerivAt_id (𝕜:=ℝ) x).neg
  have e : encodeFlat d ∘ Neg.neg = encodeFlat d := funext (negative d)
  have g := a.hasFDerivAt.comp x n
  rw [e] at g
  exact DFunLike.congr_fun (g.unique b.hasFDerivAt) v

theorem lift_right (d : Bool) (m : p.2 ≠ 0) (v : C2) :
    fderiv ℝ (capLift d p.2) p (fderiv ℝ (encodeFlat d) (capLift d p.2 p) v) = v := by
  let L := fderiv ℝ (encodeFlat d) (capLift d p.2 p)
  have j : Function.Surjective L := fun y => ⟨_,lift_inverse d m y⟩
  exact (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mpr j (lift_inverse d m _)

theorem onto (m : lead d x ≠ 0) : Function.Surjective (fderiv ℝ (encodeFlat d) x) := by
  have j := normal m
  have e := encode_capLift_center d j
  intro y
  have g := lift_inverse d j y
  rcases sheets (base_lead d j) m e with u|u
  · rw [u] at g; exact ⟨_,g⟩
  rw [u,←neg_neg (fderiv ℝ (capLift d (encodeFlat d x).2) (encodeFlat d x) y),negative_d m] at g
  exact ⟨_,g⟩

end Ricci5.Collar
