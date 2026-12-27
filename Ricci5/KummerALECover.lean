import Ricci5.KummerALEAffineMatch
import Ricci5.KummerMarkedConeForms

/-! # Compatibility with the punctured double cover and its quaternion marking -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

def coverVector (c e : ℂ) (y : C2) : C2 :=
  ((e*y.1 - c*conj y.2)/2,(e*y.2 + c*conj y.1)/2)

def coverShift (b : ℝ) (u : Spin) (y : C2) : C2 :=
  coverVector (turn b (flatNorm y)*slant u) (twist u) y

def rawLift (c e : ℂ) (p : C2) : C2 :=
  let l : ℂ := CapMetric.weight p.1
  let z := p.2
  (c*l^2*conj (z^2)/2, (e*z - c*l*Complex.normSq z*conj (p.1*z))/2)

def lifted (side : Bool) (b : ℝ) (u : Spin) (p : C2) :=
  rawLift (signedSlant side u / scaleSq b (squareCover p)) (twist u) p

variable [FlatShape]

theorem lifted_square (d : Bool) (b : ℝ) (u : Spin) (p : C2) :
    fderiv ℂ squareCover p (lifted d b u p) = affineField d b u (squareCover p) := by
  rw [squareCover_derivative]
  apply Prod.ext
  · rfl
  simp only [lifted,rawLift,affineField,fibreVector,squareCover,Complex.ofReal_pow,←Complex.mul_conj,map_mul,map_pow]
  ring

theorem flat_lift (d : Bool) (c e : ℂ) (p : C2) :
    fderiv ℂ (coverFlat d) p (rawLift (if d then -c else c) e p) =
      coverVector (flatNorm (coverFlat d p)*c) e (coverFlat d p) := by
  rw [flatNorm_cover]
  cases d <;> simp only [coverFlat,Bool.false_eq_true,ite_false,ite_true,
    northFlat_derivative,southFlat_derivative]
  all_goals
    apply Prod.ext <;>
      simp only [rawLift,coverVector,northFlat,southFlat,CapMetric.weight,Complex.ofReal_mul,
        Complex.ofReal_add,Complex.ofReal_one,←Complex.mul_conj,map_mul,map_pow] <;> ring

theorem lifted_flat (d : Bool) (b : ℝ) (u : Spin) (p : C2) :
    fderiv ℂ (coverFlat d) p (lifted d b u p) = coverShift b u (coverFlat d p) := by
  have h : scaleSq b (squareCover p) = rad b (flatNorm (coverFlat d p))^2 := by
    rw [scaleSq,fibreSquare,←radiusSq_square,radiusSq_cover d,rad_sq]
  have k : signedSlant d u / (scaleSq b (squareCover p):ℂ) =
      if d then -(slant u/scaleSq b (squareCover p)) else slant u/scaleSq b (squareCover p) := by
    cases d <;> simp [signedSlant,neg_div]
  rw [lifted,k,flat_lift,h,coverShift,turn,Complex.ofReal_div]
  congr 1
  ring

end Ricci5.ALE
