import Ricci5.KummerBochnerRealization
import Ricci5.KummerBochnerPositive

/-! # Evolution of the actual pushed symbol at a point of a moving solution -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

open Jet
variable {u v : Ix → Jet a} {B₀ : Square} {C₀ : Row → Square}

variable {I : Type*} [Fintype I] {ξ : I → Field} {b : Ix → Field} {Z : I → Ix → Field}
  {m : Ix → Ix → Field} {φ : Ix → Field}

def jacobian (φ : Ix → Field) (z : Y) (i j : Ix) := ds j (φ i) z

def image (m : Ix → Ix → Field) (Z : I → Ix → Field) (ξ : I → Field)
    (φ : Ix → Field) (i j : Ix) : Field := transported m Z ξ (φ i) (φ j)

def productD (q : Coeff J) (φ : Ix → Field) (p : Ix → Ix → Field) (z : Y) (i j k : Ix) :=
  ∑ l, gradient (symbol q z) (jacobian φ z i) l * ds l (p j k) z

def evaluateAt (m : Ix → Ix → Field) (z : Y) : Square := fun i j => m i j z

def driving (T : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (F : Field) (z : Y) :=
  q.principal T F z - advect (rawDrift T q b Z ξ) F z

def Evolution (T : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (m : Ix → Ix → Field) (z : Y) :=
  Evolve (inverse T q z m Z ξ) (speed T q b Z ξ z) (speedD T q b Z ξ z)
    (lower (inverse T q z m Z ξ))

structure Moving (T α : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (m : Ix → Ix → Field) (φ : Ix → Field) (z : Y) : Prop extends
    Description T α q b Z ξ m z where
  solution : Evolution T q b Z ξ m z
  coord : ∀ i, Germ T α q b Z ξ (φ i) z
  basis : invertible (jacobian φ z)

namespace Moving
variable (r : Moving T α q b Z ξ m φ z)
include r

theorem regular (i j : Ix) : Second T α (image m Z ξ φ i j) z :=
  transport_reg (r.coord i) (r.coord j) r.second

theorem identity (i j : Ix) :
    code T q z (image m Z ξ φ i j) =
      gram (inverse T q z m Z ξ) (fun l => partialHeat T q z b Z ξ (φ l)) i j :=
  transport_code (r.coord i) (r.coord j) r.second

theorem values :
    evaluateAt (image m Z ξ φ) z = raise (jacobian φ z) (symbol q z) := by
  funext i j
  exact (congrArg Jet.v (r.identity i j)).trans (gram_val r.metric _ i j)

theorem positive : Positive (mat (evaluateAt (image m Z ξ φ) z)) := by
  rw [r.values]
  exact positive_gram (pos_symbol r.frame.elliptic.positive) r.basis

theorem equation (i j : Ix) :
    driving T q b Z ξ (image m Z ξ φ i j) z =
      forcing (evaluateAt (image m Z ξ φ) z) (productD q φ (image m Z ξ φ) z) i j := by
  let P l := partialHeat T q z b Z ξ (φ l)
  let G := inverse T q z m Z ξ
  have e : productD q φ (image m Z ξ φ) z = changeD G P := by
    funext i j k
    unfold changeD tangent
    rw [show gram G P j k = _ from (r.identity j k).symm]
    rfl
  rw [e,r.values]
  change act (speed T q b Z ξ z) (code T q z (image m Z ξ φ i j)) = _
  rw [r.identity]
  exact image_equation (r:=P) r.metric (pos_inv (pos_symbol r.frame.elliptic.positive))
    r.basis r.solution (fun l =>
      r.toDescription.row (((r.coord l).near.self_of_nhdsWithin r.point).2.1)) i j

end Moving

end Ricci5.Bochner
