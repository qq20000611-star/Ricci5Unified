import Ricci5.KummerLensZoom

/-! # A centered parabolic interval with both time boundaries respected -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

def start (T r t : ℝ) := max 0 (min (T-r^2) (t-3/4*r^2))
def early (r t : ℝ) := decide (t ≤ 3/4*r^2)
def center (T r t : ℝ) := (t-start T r t)/r^2

structure Admits (T r t : ℝ) : Prop where
  pos : 0 < r
  fits : 2*r^2 ≤ T
  time : t ∈ Icc 0 T

namespace Admits
variable (a : Admits T r t)
include a

omit a in
theorem nn : 0 ≤ start T r t := le_max_left _ _
theorem end_le : start T r t + r^2 ≤ T := by
  rw [start]
  exact le_sub_iff_add_le.mp (max_le (by linarith [a.fits,sq_nonneg r]) (min_le_left _ _))

omit a in
theorem begins (h : early r t) : start T r t = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (of_decide_eq_true h)))

omit a in
theorem not_early (h : early r t = false) :
    start T r t ≤ t - 3/4*r^2 :=
  max_le (sub_nonneg.mpr (le_of_lt (not_le.mp (of_decide_eq_false h)))) (min_le_right _ _)

theorem left : start T r t ≤ t :=
  max_le a.time.1 ((min_le_right _ _).trans (sub_le_self _ (by positivity)))

theorem right : t ≤ start T r t + r^2 := by
  rw [start,←sub_le_iff_le_add]
  exact le_max_of_le_right (le_min (by linarith [a.time.2]) (by nlinarith [sq_nonneg r]))

theorem maps (h : s ∈ Icc (0:ℝ) 1) :
    start T r t + r^2*s ∈ Icc 0 T :=
  ⟨add_nonneg nn (mul_nonneg (sq_nonneg _) h.1),
    (add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) h.2) _).trans a.end_le⟩

theorem marked : center T r t ∈ Icc (Weighted.start (early r t)) 1 := by
  have p := sq_pos_of_pos a.pos
  refine ⟨?_,(div_le_iff₀ p).mpr (by linarith [a.right])⟩
  apply (le_div_iff₀ p).mpr
  cases e : early r t
  · change 1/2*r^2 ≤ _
    nlinarith [not_early (T:=T) e]
  change 0*r^2 ≤ _
  linarith [a.left]

end Admits

end Ricci5.Reading
