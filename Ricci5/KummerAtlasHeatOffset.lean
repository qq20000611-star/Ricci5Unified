import Ricci5.KummerAtlasHeatGerm

/-! # Regularity of the coefficients of the error operator -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

theorem smooth_local (k : Fraction α) (h : ContDiff ℝ ∞ F) : Local T α F z :=
  Local.c1 k (h.contDiffAt.of_le (by simp))

theorem ds_smooth (h : ContDiff ℝ ∞ F) (i : Ix) : ContDiff ℝ ∞ (ds i F) :=
  smooth_ds (n:=∞) (by simpa using h) i

theorem rate_local (k : Fraction α) (p : 0 < T) (h : ContDiff ℝ ∞ F) :
    Local T α (rate T F) z := by
  apply (smooth_local k (smooth_pd h none)).congr
  filter_upwards [self_mem_nhdsWithin] with y e
  have b : Along none F (pd none F) := by
    intro x
    simpa using pd_diff h none x 0
  exact ((b.temporal _ _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc p _ e)).symm

variable [Fintype J] {q : Coeff J} {b : J → Field}

omit [Fintype J] in
theorem Regular.principal (a : Regular T α q z) (k : Fraction α) (p : 0 < T)
    (h : ContDiff ℝ ∞ F) : Local T α (q.principal T F) z :=
  (rate_local k p h).sub (Local.total fun i => Local.total fun j =>
    (a.A i j).mul (smooth_local k (ds_smooth (ds_smooth h j) i)))

omit [Fintype J] in
theorem Regular.contract (a : Regular T α q z) (k : Fraction α)
    (h : ContDiff ℝ ∞ F) (c d : J) : Local T α (q.contract c d F) z :=
  ((a.D c d).mul (smooth_local k h)).add
    (Local.total fun i => (a.B c d i).mul (smooth_local k (ds_smooth h i)))

theorem Regular.act (a : Regular T α q z) (k : Fraction α) (p : 0 < T)
    (h : ∀ d, ContDiff ℝ ∞ (b d)) (c : J) : Local T α (q.act T b c) z :=
  (a.principal k p (h c)).sub (Local.total fun d => a.contract k (h d) c d)

theorem Regular.offset (a : Regular T α q z) (k : Fraction α) (p : 0 < T)
    (h : ∀ d, ContDiff ℝ ∞ (b d)) (c : J) (o : Dir) : Local T α (q.offset T b c o) z := by
  cases o with
  | none => exact a.act k p h c
  | some i =>
    have u : Local T α (q.cross (b c) i) z := Local.total fun j =>
      ((a.A i j).add (a.A j i)).mul (smooth_local k (ds_smooth (h c) j))
    exact u.neg.sub (Local.total fun d => (a.B c d i).mul (smooth_local k (h d)))

theorem Coeff.offset_zero (q : Coeff J) (e : ∀ c, b c =ᶠ[𝓝 z] 0)
    (c : J) (o : Dir) : q.offset T b c o z = 0 := by
  cases o with
  | none => exact (q.act_congr (V:=0) e c).trans (q.act_zero _ c)
  | some i =>
    simp [offset,cross,fun j => (same_ds (e c) j).eq_of_nhds,fun d => (e d).eq_of_nhds]

end Ricci5.AtlasHeat
