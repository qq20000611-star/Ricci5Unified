import Ricci5.KummerHeatChangeHessian

/-! # Second order symbol and first order term after a space-time chart change -/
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

def pullOp (q : Coeff J) (φ ψ : Ix → Field) : Coeff (Ix × Ix) :=
  chartOp (fun i j y => raise (jacobian φ (moveTo ψ y)) (symbol q (moveTo ψ y)) i j)

def lap (q : Coeff J) (F : Field) (z : Y) :=
  ∑ i, ∑ j, q.A i j z * ds i (ds j F) z

namespace Sheet
variable (r : Sheet T α φ ψ D R)
include r

theorem pull_values (q : Coeff J) (u : z ∈ D) (i j : Ix) :
    (pullOp q φ ψ).A i j (moveTo φ z) = raise (jacobian φ z) (symbol q z) i j := by
  simp only [pullOp,chartOp,r.left u]

theorem lap_chain (q : Coeff J) (h : high T α D F) (u : z ∈ D) :
    lap q F z = lap (pullOp q φ ψ) (F ∘ moveTo ψ) (moveTo φ z) +
      ∑ j, ds j (F ∘ moveTo ψ) (moveTo φ z) * lap q (φ j) z := by
  simp only [lap,r.second_chain h u,r.pull_values q u,raise,form,jacobian,symbol,
    mul_add,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1
  · rw [swap_four,Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem principal_chain (q : Coeff J) (h : high T α D F) (u : z ∈ D) :
    (pullOp q φ ψ).principal T (F ∘ moveTo ψ) (moveTo φ z) = q.principal T F z -
      ∑ j, ds j (F ∘ moveTo ψ) (moveTo φ z) * q.principal T (φ j) z := by
  change rate T _ _ - lap _ _ _ = rate T F z - lap q F z -
    ∑ j, ds j (F ∘ moveTo ψ) (moveTo φ z) * (rate T (φ j) z - lap q (φ j) z)
  rw [r.lap_chain q h u,r.inverse_rate h u]
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

end Sheet

end Ricci5.HeatChange
