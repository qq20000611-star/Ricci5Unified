import Ricci5.KummerHeatChangeSymbol

/-! # Elimination of drift by the heat-coordinate equation -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

namespace Sheet
variable (r : Sheet T α φ ψ D R)
include r

theorem advect_chain (h : high T α D F) (u : z ∈ D) (d : Ix → Field) :
    advect d F z = ∑ j, ds j (F ∘ moveTo ψ) (moveTo φ z) * advect d (φ j) z := by
  simp only [advect,r.pull_ds h u,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem heat_chain (h : high T α D F) (u : z ∈ D) {d : Ix → Field}
    (e : ∀ j, q.principal T (φ j) z = advect d (φ j) z) :
    (pullOp q φ ψ).principal T (F ∘ moveTo ψ) (moveTo φ z) =
      q.principal T F z - advect d F z := by
  rw [r.principal_chain q h u,r.advect_chain h u d]
  simp only [e]

theorem along_chain (h : high T α D F) (u : z ∈ D) (q : Coeff J)
    (p : pos q z) (i : Ix) :
    (∑ l, gradient (symbol q z) (jacobian φ z i) l * ds l F z) =
      ∑ j, (pullOp q φ ψ).A i j (moveTo φ z) * ds j (F ∘ moveTo ψ) (moveTo φ z) := by
  have b : Bochner.Symm (symbol q z) := p.1
  simp only [r.pull_ds h u,r.pull_values q u,gradient,raise,form,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [b k l]; unfold jacobian; ring

theorem pos (u : z ∈ D) (p : Upgrade.pos q z) :
    Upgrade.pos (pullOp q φ ψ) (moveTo φ z) := by
  have e : symbol (pullOp q φ ψ) (moveTo φ z) = raise (jacobian φ z) (symbol q z) :=
    funext fun i => funext (r.pull_values q u i)
  change Positive (mat (symbol (pullOp q φ ψ) (moveTo φ z)))
  rw [e]
  exact positive_gram (pos_symbol p) (r.basis z u)

end Sheet

end Ricci5.HeatChange
