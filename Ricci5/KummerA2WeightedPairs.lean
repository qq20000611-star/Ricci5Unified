import Ricci5.KummerA2Close

/-! # Pairs at arbitrary separation, including a point on the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def pairCost (s : Collar) (a θ : ℝ) :=
  wall s a θ + 2 * wall s a θ * (s.part⁻¹ + 1)^a

theorem wall_pair (s : Collar) (a θ : ℝ) : wall s a θ ≤ pairCost s a θ := by
  have := s.part_pos
  have := wall_pos s a θ
  exact le_add_of_nonneg_right (by positivity)
theorem pairCost_pos (s : Collar) (a θ : ℝ) : 0 < pairCost s a θ :=
  (wall_pos _ _ _).trans_le (wall_pair _ _ _)

variable {r : Radius} {s : Collar} {T a θ M h : ℝ} {F : Field} {z y : Y}

theorem Tail.pair (f : Tail r s T a θ M F) (x : z ∈ slab T) (t : y ∈ slab T)
    (p : 0 < h) (j : Near z y h) :
    |F y-F z| ≤ pairCost s a θ * M * (r.ρ z.2 + h)^(1+θ-a) * h^a := by
  have n := r.nn z.2
  have m := f.nn
  have v := wall_pos s a θ
  have P := pairCost_pos s a θ
  have w := s.part_pos
  have q := f.exp.weight
  have g := f.exp.pos
  rcases le_total h (s.part * r.ρ z.2) with c|c
  · apply (f.close x t p j c).trans
    gcongr
    · exact wall_pair _ _ _
    · linarith
  have b (u : Y) (l : u ∈ slab T) (e : r.ρ u.2 ≤ r.ρ z.2 + h) :
      |F u| ≤ wall s a θ * M * (r.ρ z.2 + h)^(1+θ) :=
    (f.center l).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (r.nn u.2) e f.exp.source.le) (by positivity))
  apply (abs_sub _ _).trans
  apply (add_le_add (b y t (r.shift j)) (b z x (by linarith))).trans
  have u := Real.rpow_le_rpow (add_pos_of_nonneg_of_pos n p).le (separate s c) g.le
  rw [Real.mul_rpow (by positivity) p.le] at u
  rw [source_split (add_pos_of_nonneg_of_pos n p) θ a,←two_mul]
  calc
    _ ≤ 2 * (wall s a θ * M * ((r.ρ z.2+h)^(1+θ-a)*((s.part⁻¹+1)^a*h^a))) := by gcongr
    _ = 2 * wall s a θ * (s.part⁻¹+1)^a * M * (r.ρ z.2+h)^(1+θ-a)*h^a := by ring
    _ ≤ _ := by unfold pairCost; gcongr; exact le_add_of_nonneg_left v.le

end Ricci5.Kummer.AxisHeat
