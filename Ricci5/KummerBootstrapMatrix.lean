import Ricci5.KummerBootstrapSmooth

/-! # Closure of regularity classes under nonsingular matrix inversion -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {P Q : Field → Prop} {n : ℕ} {i j : Ix}

open Matrix

namespace Rule
variable (a : Rule D P)
include a

theorem prod {I : Type*} [Fintype I] {f : I → Field}
    (h : ∀ i, P (f i)) : P (fun y => ∏ i, f i y) := by
  classical
  have r (s : Finset I) : P (fun y => ∏ i ∈ s, f i y) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact a.const 1
    | insert i s e ih => simp only [Finset.prod_insert e]; exact a.mul (h i) ih
  exact r _

variable {I : Type*} [Fintype I] [DecidableEq I] {m : Y → Matrix I I ℝ}
  (c : ∀ i j, P (fun y => m y i j))
include c

theorem det : P (fun y => (m y).det) := by
  simp only [det_apply']
  exact a.total fun σ => a.mul (a.const _) (a.prod fun i => c (σ i) i)

theorem adj (i j : I) : P (fun y => (m y).adjugate i j) := by
  simp only [adjugate_apply]
  refine a.det (m:=fun y => (m y).updateRow j (Pi.single i 1)) ?_
  intro l n
  by_cases h : l = j
  · subst l; simp only [updateRow_self]; exact a.const _
  simp only [updateRow_ne h]; exact c l n

theorem inverse (u : ∀ y ∈ D, IsUnit (m y)) (i j : I) : P (fun y => (m y)⁻¹ i j) := by
  have d y h := (isUnit_iff_isUnit_det _).mp (u y h)
  have b := a.inv (a.det c) (fun y h => (d y h).ne_zero)
  exact a.congr (a.mul b (a.adj c i j)) fun y _ => by
    simp [Matrix.inv_def,Ring.inverse_eq_inv]

end Rule

end Ricci5.Bootstrap
