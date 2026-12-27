import Ricci5.KummerB3Density

/-! # The infinitesimal action on the intersection form -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


theorem wedge_slot {A B : Mat} (a : Aᵀ = -A) (b : Bᵀ = -B) (C : Mat) :
    wedge (action C A) B + wedge A (action C B) = C.trace * wedge A B := by
  have diag {G : Mat} (s : Gᵀ = -G) (i : I) : G i i = 0 := by
    linarith [skew_entry s i i]
  simp only [wedge,action,Matrix.add_apply,Matrix.mul_apply,transpose_apply,trace,
    diag_apply,Fin.sum_univ_four,diag a,diag b,
    skew_entry a 0 1,skew_entry a 0 2,skew_entry a 1 2,skew_entry a 1 3,
    skew_entry a 2 3,skew_entry b 0 1,skew_entry b 0 2,
    skew_entry b 1 2,skew_entry b 1 3,skew_entry b 2 3]
  ring

def densityRate (C A : Mat) := (C.trace/2) • A - action C A

theorem rate_wedge {A B : Mat} (a : Aᵀ = -A) (b : Bᵀ = -B) (C : Mat) :
    wedge (densityRate C A) B + wedge A (densityRate C B) = 0 := by
  have f (r : ℝ) (U V : Mat) :
      wedge (r • A - U) B + wedge A (r • B - V) =
        2*r*wedge A B - (wedge U B + wedge A V) := by
    simp only [wedge,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [densityRate,densityRate,f,wedge_slot a b]
  ring

theorem wedge_d {A B : ℝ → Mat} {a b : Mat} {t : ℝ}
    (h : HasDerivAt A a t) (k : HasDerivAt B b t) :
    HasDerivAt (fun r => wedge (A r) (B r)) (wedge a (B t) + wedge (A t) b) t := by
  have e i j l m :=
    (entry_derivative h i j).fun_mul (entry_derivative k l m)
  have d := ((((e 0 1 2 3).sub (e 0 2 1 3)).add (e 0 3 1 2)).add (e 1 2 0 3)).sub (e 1 3 0 2)
  apply ((d.add (e 2 3 0 1)).neg).congr_deriv
  simp only [wedge]
  ring

end Ricci5.Kummer.Projection.Tensor

