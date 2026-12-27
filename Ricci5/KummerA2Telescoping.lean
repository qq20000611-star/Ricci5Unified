import Ricci5.KummerA2Approx

/-! # The heat equation for partial sums and its pointwise defect -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

abbrev Family := ℝ → Tower

def low (B : ℝ) (u : Family) (n : ℕ) (w : Word) (z : Y) :=
  ∑ j ∈ Finset.range n, u (scale B j) w z

def total (B : ℝ) (u : Family) (w : Word) (z : Y) :=
  ∑' j, u (scale B j) w z

def trace₅ (V : Tower) (z : Y) := ∑ i, V (second i) z

def heatPart (F : Field) : Family := fun b => piece b F

variable {B T : ℝ} {F : Field} {z : Y}

theorem low_operator (B : ℝ) (u : Family) (n : ℕ) (z : Y) :
    P (low B u n) z = ∑ j ∈ Finset.range n, P (u (scale B j)) z := by
  simp only [P,low,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s:=Finset.univ)]

theorem telescoping (p : 0 < B) (f : Data F) (n : ℕ) (z : Y) :
    P (low B (heatPart F) n) z = approx (scale B n) F z - approx B F z := by
  rw [low_operator]
  simp only [heatPart,piece_equation (scale_pos p _) f,←scale_succ]
  simpa using Finset.sum_range_sub (fun j => approx (scale B j) F z) n

theorem low_time (p : 0 < B) (f : Data F) (a : Past F) (n : ℕ) (t : z.1 ≤ B^2) :
    low B (heatPart F) n dt z =
      approx (scale B n) F z + trace₅ (low B (heatPart F) n) z := by
  have d := telescoping p f n z
  rw [first_past p a z t,sub_zero] at d
  exact sub_eq_iff_eq_add.mp d

theorem P_lim (p : 0 < B) (d : T ≤ B^2) (t : z ∈ slab T) (s : 0 < z.1)
    (f : Data F) (a : Past F) (c : ContinuousOn F (slab T)) :
    Tendsto (fun n => P (low B (heatPart F) n) z) atTop (𝓝 (F z)) := by
  simp only [telescoping p f,first_past p a z (t.2.trans d),sub_zero]
  exact approx_lim B t s f (c _ t)

theorem total_past (p : 0 < B) (a : Past F) (w : Word) (t : z.1 ≤ 0) :
    total B (heatPart F) w z = 0 := by
  simp only [total,heatPart,piece_past (scale_pos p _) a w z t,tsum_zero]

end Ricci5.Kummer.AxisHeat
