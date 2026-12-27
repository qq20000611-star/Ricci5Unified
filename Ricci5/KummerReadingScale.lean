import Ricci5.KummerReadingInitial

/-! # Uniform time and space scales for all regular exterior reads -/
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

open Weighted
open Lens (zoom)
variable {p : Ultrafilter I} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

def shrink (L : Setup) := min (1/32) (Real.sqrt (duration L/16) / physical.R)
def span (L : Setup) (x : E) := shrink L * ρ x

theorem shrink_pos (L : Setup) : 0 < shrink L :=
  lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr (div_pos (duration_pos L) (by norm_num)))
    (zero_lt_one.trans_le physical.size))

theorem span_pos (L : Setup) (h : 0 < ρ x) : 0 < span L x := mul_pos (shrink_pos L) h

theorem width (L : Setup) (x : E) : 32*span L x ≤ ρ x := by
  have h : shrink L ≤ 1/32 := min_le_left _ _
  unfold span
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ ρ x from physical.radius.nn _)]

theorem span_small (L : Setup) (x : E) : (span L x)^2 ≤ duration L/16 := by
  have h : shrink L * physical.R ≤ Real.sqrt (duration L/16) :=
    (le_div_iff₀ (zero_lt_one.trans_le physical.size)).mp (min_le_right _ _)
  have q : span L x ≤ Real.sqrt (duration L/16) :=
    (mul_le_mul_of_nonneg_left (physical.dist_bound x) (shrink_pos L).le).trans h
  have e := pow_le_pow_left₀ (mul_nonneg (shrink_pos L).le (physical.radius.nn x)) q 2
  rw [Real.sq_sqrt (div_nonneg (duration_pos L).le (by norm_num))] at e
  exact e

theorem admits (a : Panel.Stage L) (h : 0 < ρ x) (m : t ∈ Icc 0 a.T) :
    Admits a.T (span L x) t :=
  ⟨span_pos L h,by linarith [a.late,span_small L x,duration_pos L],m⟩

theorem last_admits (h : 0 < ρ x) (m : t ∈ Icc 0 (duration L)) :
    Admits (duration L) (span L x) t :=
  ⟨span_pos L h,by linarith [span_small L x,duration_pos L],m⟩

end Ricci5.Reading
