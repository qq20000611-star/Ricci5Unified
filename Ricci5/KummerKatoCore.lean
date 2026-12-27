import Ricci5.KummerKatoMoment
import Ricci5.EguchiHansonScalarBlock
import Ricci5.CapFullNorm

/-! # Core observation without a compactified stationary representative -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

open Ricci5.PeriodMoments.QuaternionFrame CapMoments
variable {A B F : OpenChart → Columns} {c σ z : ℝ} {J : BlockField 1 H}

variable {I : Type*} {p : Ultrafilter I} {q : Link.PointHeat one_pos c 0}

open Kummer EHMaximum
variable [FlatShape]

structure Core (p : Ultrafilter I) where
  speed : ℝ
  positive : 0 < speed
  lower : Quantity
  subheat : AncientSubheat 1 speed 0 lower
  decay : EndPower 0 lower
  tensor : Link.PointHeat one_pos speed 0
  σ : ℝ
  C : ℝ
  estimates : tensor.Estimates σ C
  bounded : tensor.Bounded
  axial : ℝ
  moment : Moment p (tensor.val 0 axial)
  norm : ℝ × Angle → ℝ
  continuous : ContinuousOn norm strip
  regular : ∀ x : OpenChart, norm x.val = ‖tensor.val 0 axial x‖

namespace Core
variable (k₀ : Core p)

theorem vanishing :
    (∀ t ≤ 0, ∀ z i x, k₀.lower t z i x ≤ 0) ∧
    (∀ t ≤ 0, ∀ z, k₀.tensor.val t z = 0) ∧ ∀ x ∈ strip, k₀.norm x = 0 := by
  have u := k₀.moment.vanish k₀.positive k₀.estimates k₀.bounded
  refine ⟨k₀.subheat.nonpos one_pos k₀.positive.le k₀.decay.upper k₀.decay.vanish,u,
    fun _ j => Link.extend k₀.continuous (continuousOn_const (c:=0)) (fun x e => ?_) j⟩
  rw [k₀.regular ⟨x,e⟩,u 0 le_rfl k₀.axial]
  simp

structure Mark (k₀ : Core p) where
  i : Bool
  point : CanonicalForm.C2
  angle : ℝ × Angle
  coordinate : angle ∈ strip
  axial : ℝ
  mixed : Fin 4 → ℝ
  horizontal : Mat4
  base : axial^2 + 2 * (∑ j, mixed j^2) + horizontal.trace^2/4 =
    k₀.lower 0 k₀.axial i point
  centre : matrixSquare (CapHeat.centre horizontal) = k₀.norm angle^2

def matrix (a : k₀.Mark) := fullMatrix a.axial a.mixed a.horizontal

theorem zero (a : k₀.Mark) : matrixSquare (k₀.matrix a) = 0 := by
  obtain ⟨w,_,j⟩ := k₀.vanishing
  have m : 0 ≤ matrixSquare (k₀.matrix a) := by unfold matrixSquare; positivity
  refine le_antisymm ?_ m
  rw [matrix,norm_decomposition,a.base,a.centre,j _ a.coordinate]
  simpa using w 0 le_rfl k₀.axial a.i a.point

end Core

end Ricci5.Kato
