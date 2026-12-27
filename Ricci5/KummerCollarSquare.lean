import Ricci5.KummerCollarCap

/-! # The square-cover representation of the affine encoding -/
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
theorem cover_pair (d : Bool) (p : C2) : coverFlat d p = flatPair d p.1 p.2 := by
  cases d <;> simp [flatPair,coverFlat,northFlat,southFlat]

theorem cover_lead (d : Bool) (m : p.2 ≠ 0) : lead d (coverFlat d p) ≠ 0 := by
  rwa [cover_pair,lead_flatPair]

theorem cover_encode (d : Bool) (m : p.2 ≠ 0) :
    encodeFlat d (coverFlat d p) = squareCover p := by
  rw [cover_pair,encode_flatPair _ _ _ m]; rfl

theorem cover_diff (d : Bool) (m : p.2 ≠ 0) (j : C2) :
    fderiv ℝ (encodeFlat d) (coverFlat d p) (fderiv ℂ (coverFlat d) p j) =
    fderiv ℂ squareCover p j := by
  have e : encodeFlat d ∘ coverFlat d =ᶠ[𝓝 p] squareCover :=
    (continuous_snd.continuousAt.eventually_ne m).mono fun _ h => cover_encode d h
  have a := (encode_analytic d (cover_lead d m)).differentiableAt (by simp)
  have k := e.fderiv_eq (𝕜:=ℂ)
  rw [a.fderiv_restrictScalars ℝ]
  rw [fderiv_comp _ a ((coverFlat_analytic d).differentiable (by simp) p)] at k
  exact DFunLike.congr_fun k j

theorem onto_square (m : p.2 ≠ 0) : Function.Surjective (fderiv ℂ squareCover p) := by
  intro y
  refine ⟨(y.1,y.2/(2*p.2)),?_⟩
  rw [squareCover_derivative]
  exact Prod.ext rfl (mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) m))

end Ricci5.Collar
