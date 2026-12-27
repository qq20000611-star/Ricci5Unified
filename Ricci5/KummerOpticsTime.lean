import Ricci5.KummerOpticsInside

/-! # The unit observation covers a uniform time margin at both end faces -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Reading (Admits early start center)
open Microscope (atTime)
variable {S s v u : ℝ} {p : Ultrafilter I} {σ δ τ R₀ D : I → ℝ}

variable {D₁ : ℝ}

def offset (D R τ σ : ℝ) := (σ - Reading.start D R τ)/R^2

theorem time_margin (a : Admits D₁ R t) (h : s ∈ Icc 0 D₁)
    (u : |s-t| < R^2/4) : offset D₁ R t s ∈ Icc 0 1 := by
  have p := sq_pos_of_pos a.pos
  obtain ⟨k,m⟩ := abs_lt.mp u
  unfold offset
  refine ⟨div_nonneg (sub_nonneg.mpr ?_) p.le,(div_le_iff₀ p).mpr ?_⟩
  · exact max_le h.1 ((min_le_right _ _).trans (by linarith))
  change s - max 0 (min (D₁-R^2) (t-3/4*R^2)) ≤ _
  rcases le_total (D₁-R^2) (t-3/4*R^2) with j|j
  · rw [min_eq_left j]
    linarith [le_max_right (0:ℝ) (D₁-R^2),h.2]
  rw [min_eq_right j]
  linarith [le_max_right (0:ℝ) (t-3/4*R^2)]

theorem clock_eq (e : 0 < R) (r t D₁ σ y : ℝ) :
    offset D₁ R t σ + (r/R)^2*y = offset D₁ R t (σ + r^2*y) := by
  unfold offset
  field_simp
  ring

theorem delay_eq (e : 0 < R) {σ : ℝ} (u : t = σ + r^2*s) :
    offset D₁ R t σ = center D₁ R t - (r/R)^2*s := by
  rw [eq_sub_iff_add_eq,clock_eq e,←u]; rfl

end Ricci5.Optics
