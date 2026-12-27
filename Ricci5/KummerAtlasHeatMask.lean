import Ricci5.KummerAtlasHeatFrame

/-! # Nested smooth cutoffs in the product norm on space and time -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

open Metric

structure Mask (z : Y) (r s : ℝ) where
  u : Field
  smooth : ContDiff ℝ ∞ u
  nonneg : ∀ x, 0 ≤ u x
  bounded : ∀ x, u x ≤ 1
  one : ∀ x ∈ closedBall z r, u x = 1
  off : ∀ x ∉ closedBall z s, u x = 0

def mask (z : Y) {r s : ℝ} (p : 0 < r) (d : r < s) : Mask z r s :=
  let b : ContDiffBump z.1 := ⟨r,s,p,d⟩
  let c : ContDiffBump z.2 := ⟨r,s,p,d⟩
  { u := fun y => b y.1 * c y.2
    smooth := (b.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd)
    nonneg := fun _ => mul_nonneg b.nonneg c.nonneg
    bounded := fun _ => (mul_le_of_le_one_left c.nonneg b.le_one).trans c.le_one
    one := by
      intro y e
      rw [mem_closedBall,Prod.dist_eq,max_le_iff] at e
      rw [b.one_of_mem_closedBall (mem_closedBall.mpr e.1),
        c.one_of_mem_closedBall (mem_closedBall.mpr e.2),mul_one]
    off := by
      intro y e
      rw [mem_closedBall,Prod.dist_eq,not_le,lt_max_iff] at e
      rcases e with a|a
      · rw [b.zero_of_le_dist a.le,zero_mul]
      rw [c.zero_of_le_dist a.le,mul_zero] }

theorem smooth_ds {n : WithTop ℕ∞} (h : ContDiff ℝ (n+1) F) (i : Ix) :
    ContDiff ℝ n (ds i F) := by
  have w : ds i F = pd (some i) F := by
    funext z
    have a : HasFDerivAt (slice F z.1)
        ((fderiv ℝ F z).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) : E →L[ℝ] Y)) z.2 :=
      ((h.differentiable (by simp) z).hasFDerivAt).comp z.2
        ((hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id _))
    rw [ds,a.fderiv]; rfl
  rw [w]
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

end Ricci5.AtlasHeat
