import Ricci5.EguchiHansonDomainEquation

/-! # The algebraic projection in the refined Kato inequality for a left two-form -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

abbrev Three := Fin 3 → ℝ
abbrev Row := Fin 4 → Three

def symbol (B : Row) : Space4 := fun j => ∑ i, quaternionMatrix (B i) j i
def tangent (u : Three) (v : Space4) : Row := fun i k => u k * v i
def dual (v : Space4) : Row := fun i k => ∑ j, v j * generator k j i
def dot (P Q : Row) := ∑ i, ∑ k, P i k * Q i k

theorem entry_pair (u v : Three) :
    contract (quaternionMatrix u) (quaternionMatrix v) = 4 * (u ⬝ᵥ v) := by
  simp [contract,colDot,quaternionMatrix,Fin.sum_univ_four,Fin.sum_univ_three,dotProduct]
  ring

theorem dual_pair (B : Row) (v : Space4) : dot (dual v) B = v ⬝ᵥ symbol B := by
  simp [dot,dual,dotProduct,symbol,generator,quaternionMatrix,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

theorem dual_norm (v : Space4) : dot (dual v) (dual v) = 3 * (v ⬝ᵥ v) := by
  simp [dot,dual,dotProduct,generator,quaternionMatrix,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

theorem tangent_norm (u : Three) (v : Space4) : dot (tangent u v) (tangent u v) =
    (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  simp [dot,tangent,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

theorem symbol_norm (u : Three) (v : Space4) :
    symbol (tangent u v) ⬝ᵥ symbol (tangent u v) = (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  simp [tangent,dotProduct,symbol,quaternionMatrix,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

end Ricci5.Kato
