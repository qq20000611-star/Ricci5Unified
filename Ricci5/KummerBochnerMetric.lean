import Ricci5.KummerBochnerFlow

/-! # Christoffel terms tested on arbitrary gradient directions -/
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

def turn (D : Square) (i j : Ix) := D j i

theorem turn_form (D : Square) (r s : Row) : form (turn D) r s = form D s r := by
  unfold form turn
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem raise_eval (h : Symm a) (D : Square) (r s : Row) :
    form (raise a D) r s = form D (gradient a r) (gradient a s) := by
  have e : raise a D = push D a := by
    funext i j
    simp only [raise,push,fun k => h k i,fun k => h k j]
  rw [e,←contract_frame]
  rfl

theorem slot_eval (h : Symm a) (g : Ix → Ix → Jet a) (p r s : Row) :
    form (slot g p) r s = form (atGrad g s) r p := by
  simp only [form,slot,atGrad,gradient,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [h k l]; ring

theorem at_symm (h : MetricJet g) (p : Row) : Symm (atGrad g p) :=
  fun i j => by simp only [atGrad,h.symm i j]

theorem christ_eval (h : MetricJet g) (p r s : Row) :
    2 * form (christ g p) r s =
      form (atGrad g s) p r + form (atGrad g r) p s - form (atGrad g p) r s := by
  rw [swap (at_symm h s) p r,swap (at_symm h r) p s,
    ←slot_eval h.sym,←slot_eval h.sym,←turn_form (slot g p) r s]
  simp only [form,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold turn christ; ring

theorem compatibility (h : MetricJet g) (c : Lowered g C₀) (p r s : Row) :
    form (atGrad g s) p r =
      form (C₀ p) (gradient a r) (gradient a s) +
      form (C₀ r) (gradient a p) (gradient a s) := by
  rw [←raise_eval h.sym,←raise_eval h.sym,c,c]
  linarith [christ_eval h p r s,christ_eval h r p s,swap (at_symm h s) p r]

end Ricci5.Bochner
