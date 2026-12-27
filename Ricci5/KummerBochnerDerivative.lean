import Ricci5.KummerBochnerMetric

/-! # Metric compatibility in spatial derivatives of heat-coordinate contractions -/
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

def tangent (a : Square) (p : Row) (x : Jet a) := ∑ l, gradient a p l * x.d l

theorem gradient_hit (a D : Square) (p r : Row) :
    (∑ i, ∑ j, ∑ l, gradient a p l * (a i j * D i l * r j)) =
      form D (gradient a r) (gradient a p) := by
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show gradient a r i = ∑ j, a i j * r j from rfl,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tangent_form (h : MetricJet g) (u v : Ix → Jet a) (p : Row) :
    tangent a p (form g u v) = form (atGrad g p) (vals u) (vals v) +
      form (derivs u) (gradient a (vals v)) (gradient a p) +
      form (derivs v) (gradient a (vals u)) (gradient a p) := by
  have b : (∑ i, ∑ j, ∑ l, gradient a p l * (a i j * vals u i * derivs v j l)) =
      form (derivs v) (gradient a (vals u)) (gradient a p) := by
    rw [←gradient_hit,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [h.sym i j]; ring
  rw [←b,←gradient_hit]
  simp only [tangent,form,sum_d,mul_d_apply,mul_v,h.values,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv =>
    lhs
    arg 2; ext i
    rw [Finset.sum_comm]
  simp only [atGrad,vals,derivs,Finset.sum_mul,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem add_form (D E : Square) (p r : Row) :
    form (D+E) p r = form D p r + form E p r := by
  simp only [form,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem tangent_cov (h : MetricJet g) (c : Lowered g C₀) (u v : Ix → Jet a) (p : Row) :
    tangent a p (form g u v) =
      form (hess C₀ u) (gradient a (vals v)) (gradient a p) +
      form (hess C₀ v) (gradient a (vals u)) (gradient a p) := by
  rw [tangent_form h,compatibility h c,hess,hess,add_form,add_form]
  ring

end Ricci5.Bochner
