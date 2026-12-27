import Ricci5.KummerALEMarking
import Ricci5.EguchiHansonEulerAffineJet
import Ricci5.EguchiHansonExhaustion

/-! # Lie field on the two O(−2) charts including the exceptional sphere -/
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

def slant (u : Spin) : ℂ := (u 0:ℂ) - Complex.I * u 1
def twist (u : Spin) : ℂ := Complex.I * u 2
def signedSlant (side : Bool) (u : Spin) := if side then -slant u else slant u
def scaleSq (b : ℝ) (p : C2) := Real.sqrt (fibreSquare p + b^2)
def fibreVector (c e : ℂ) (p : C2) : C2 :=
  let l : ℂ := CapMetric.weight p.1
  (c * l^2 * conj p.2/2, e * p.2 - c * l * (Complex.normSq p.2:ℂ) * conj p.1)

def affineField (side : Bool) (b : ℝ) (u : Spin) (p : C2) :=
  fibreVector (signedSlant side u / scaleSq b p) (twist u) p

theorem on_sphere (d : Bool) (b : ℝ) (u : Spin) (s : ℂ) :
    affineField d b u (s,0) = 0 := by
  simp [affineField,fibreVector]

variable [FlatShape]

theorem scaleSq_pos (hb : 0 < b) (p : C2) : 0 < scaleSq b p :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (fibreSquare_nonneg p) (sq_pos_of_pos hb))

theorem scaleSq_change (b : ℝ) (h : p.1 ≠ 0) :
    scaleSq b (affineChange p) = scaleSq b p := by
  rw [scaleSq,EHMaximum.fibreSquare_change h]
  rfl

theorem fibreVector_change (h : p.1 ≠ 0) (c e : ℂ) :
    fderiv ℂ affineChange p (fibreVector c e p) =
      fibreVector (-c) e (affineChange p) := by
  have k := (map_ne_zero_iff (conj : ℂ →+* ℂ) (by exact (starRingEnd ℂ).injective)).mpr h
  rw [change_derivative h]
  apply Prod.ext <;> simp only [fibreVector,affineChange,weight_inv h,
    Complex.ofReal_div,←Complex.mul_conj,map_inv₀,map_mul,map_pow] <;>
    simp only [CapMetric.weight] <;>
    push_cast <;> simp only [←Complex.mul_conj] <;> field_simp
  ring

theorem affineField_change (h : p.1 ≠ 0) (b : ℝ) (u : Spin) :
    fderiv ℂ affineChange p (affineField false b u p) =
      affineField true b u (affineChange p) := by
  simp [affineField,signedSlant,fibreVector_change h,scaleSq_change b h,neg_div]

end Ricci5.ALE
