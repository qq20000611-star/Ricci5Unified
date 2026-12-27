import Ricci5.KummerAtlasHeatSecond

/-! # Local smooth coefficients lie in the parabolic Hölder classes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

theorem Half.c1 (k : Fraction α) (h : ContDiffAt ℝ 1 F z) : Half T α F z := by
  obtain ⟨C,D,d,u⟩ := h.exists_lipschitzOnWith
  obtain ⟨S,a,M,p,v,_⟩ := Local.c1 (T:=T) k h
  have b : 0 ≤ (C:ℝ) := by positivity
  refine ⟨D ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds d) a,C+2*M,by positivity,
    (v.restrict inter_subset_right).mono (by linarith),?_⟩
  intro x q y e r w j i
  rcases le_total r 1 with m|m
  · rw [←Real.dist_eq]
    apply (u.dist_le_mul y e.1 x q.1).trans
    have l : r^2 ≤ r^(1+α) := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge w m (by norm_num; linarith [k.lt])
    refine mul_le_mul (by linarith) ?_ dist_nonneg (by positivity)
    rw [Prod.dist_eq,Real.dist_eq,i,dist_self,max_eq_left (abs_nonneg _)]
    exact j.time.trans l
  exact (abs_sub _ _).trans ((add_le_add (v y e.2) (v x q.2)).trans
    ((show M+M ≤ C+2*M by linarith).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow m (by linarith [k.pos])))))

theorem ds_pd (h : DifferentiableAt ℝ F z) (i : Ix) : ds i F z = pd (some i) F z := by
  have a : HasFDerivAt (slice F z.1)
      ((fderiv ℝ F z).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) z.2 :=
    h.hasFDerivAt.comp z.2 ((hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id _))
  rw [ds,a.fderiv]
  rfl

theorem ds_c {n : WithTop ℕ∞} (h : ContDiffAt ℝ (n+1) F z) (i : Ix) :
    ContDiffAt ℝ n (ds i F) z := by
  apply ((h.fderiv_right (m:=n) le_rfl).clm_apply (contDiffAt_const (c:=dir (some i)))).congr_of_eventuallyEq
  have u := h.of_le (show (1 : WithTop ℕ∞) ≤ n+1 by exact le_add_self)
  filter_upwards [u.eventually (by simp)] with y r
  exact ds_pd (r.differentiableAt one_ne_zero) i

theorem First.c2 (k : Fraction α) (h : ContDiffAt ℝ 2 F z) : First T α F z := by
  have a := h.of_le (show (1:WithTop ℕ∞) ≤ 2 by decide)
  refine ⟨?_,Local.c1 k a,Half.c1 k a,fun i => Local.c1 k (ds_c h i)⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually (by simp))] with y e
  exact (Smooth.of_c2 (T:=T) e).space.differentiableAt (by simp)

theorem rate_pd (p : 0 < T) (a : z ∈ slab T) (h : DifferentiableAt ℝ F z) :
    rate T F z = pd none F z := by
  have b : HasDerivAt (fun t => (t,z.2)) (dir none) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
  exact (h.hasFDerivAt.comp_hasDerivAt _ b).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc p _ a)

theorem Second.c3 (k : Fraction α) (p : 0 < T) (h : ContDiffAt ℝ 3 F z) :
    Second T α F z := by
  have a := h.of_le (show (2:WithTop ℕ∞) ≤ 3 by decide)
  refine ⟨?_,First.c2 k a,fun i => First.c2 k (ds_c h i),?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (a.eventually (by simp))] with y e
    exact Smooth.of_c2 e
  apply (Local.c1 k ((a.fderiv_right (m:=1) le_rfl).clm_apply
    (contDiffAt_const (c:=dir none)))).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (a.eventually (by simp)),self_mem_nhdsWithin]
    with y e u
  exact (rate_pd p u (e.differentiableAt (by simp))).symm

end Ricci5.AtlasHeat
