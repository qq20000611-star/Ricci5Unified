import Ricci5.KummerLocalCoordsRamp

/-! # Ramped forcing and the actual drift equation for the bounded inverse -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

theorem ramp_source (t : ℝ) (p : 0 < r) (u : r ≤ 1) (k : Fraction α)
    (n : 0 ≤ M) (a : Bdd (slab T) F M) (c : Osc (slab T) F α M) :
    Source T α (3*M/r) (fun _ : Unit => extend T (ramp t r * F)) := by
  have v : M ≤ 3*M/r := (le_div_iff₀ p).mpr (by nlinarith)
  refine ⟨by positivity,fun _ => extend_rough k (by positivity) ?_ ?_⟩
  · intro y h
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ramp_range t r y)).trans ((a y h).trans v)
  intro x l y m s w b
  have A := mul_le_mul (ramp_range t r y) (c l m w b) (abs_nonneg _) zero_le_one
  have B := mul_le_mul (ramp_osc t p u k l m w b) (a x l) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at A B
  simp only [Pi.mul_apply]
  apply (abs_sub_le _ (ramp t r y * F x) _).trans
  rw [←mul_sub,←sub_mul]
  apply (add_le_add A B).trans
  have e : 1*M ≤ M/r := (le_div_iff₀ p).mpr (by nlinarith)
  rw [←mul_assoc]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right e (show 0 ≤ s^α by positivity)) _).trans_eq
    (by ring)

theorem actual {u : Unit → Tower} {f : Unit → Field} (k : Fraction α) (p : 0 < T)
    (h : Control T α M u) (e : Satisfies T (evolution T q b) f u) (m : z ∈ slab T) :
    q.principal T (u () []) z = f () z + advect b (u () []) z := by
  rw [q.principal_eq k (h.par ()) h.nn p m,e _ _ m,evolution_eq _ _ _ m]
  simp only [expression,Coeff.correction,advect,
    fun j => Tower.ds_eq k (h.par ()) h.nn j (w:=[]) (by decide) m]
  ring

end Ricci5.LocalCoords
