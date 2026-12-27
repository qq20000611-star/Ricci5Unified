import Ricci5.KummerAtlasHeatClassical

/-! # Chain rules for first and second order parabolic germs across a fixed chart change -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {g : E → E}

def tangent (g : E → E) (i j : Ix) (z : Y) := (fderiv ℝ g z.2 (e i)) j

theorem tangent_c (h : ContDiffAt ℝ 3 g z.2) (i j : Ix) :
    ContDiffAt ℝ 2 (tangent g i j) z := by
  have b : ContDiffAt ℝ 2 (fun y : Y => fderiv ℝ g y.2 (e i)) z :=
    ((h.fderiv_right (m:=2) le_rfl).comp _ contDiffAt_snd).clm_apply contDiffAt_const
  exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.contDiffAt.comp _ b

theorem chain (h : DifferentiableAt ℝ g z.2) (q : SpatialAt F (change g z)) (i : Ix) :
    ds i (fun y => F (change g y)) z = ∑ j, ds j F (change g z) * tangent g i j z := by
  change fderiv ℝ (slice F z.1 ∘ g) z.2 _ = _
  rw [fderiv_comp (f:=g) (g:=slice F z.1) z.2 q h]
  exact vec_expand (fderiv ℝ (slice F z.1) (g z.2)) (fderiv ℝ g z.2 (e i))

theorem change_lim (h : ContinuousAt g z.2) :
    Tendsto (change g) (𝓝[slab T] z) (𝓝[slab T] (change g z)) := by
  have c : ContinuousAt (change g) z :=
    continuousAt_fst.prodMk_nhds (h.comp continuousAt_snd)
  exact c.continuousWithinAt.tendsto_nhdsWithin (fun _ w => w)

theorem First.chain (h : ContDiffAt ℝ 3 g z.2) (q : First T α F (change g z)) (i : Ix) :
    (fun y => ∑ j, ds j F (change g y) * tangent g i j y) =ᶠ[𝓝[slab T] z]
      ds i (fun y => F (change g y)) := by
  filter_upwards [(change_lim h.continuousAt).eventually q.near,
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd (h.eventually (by simp)))] with y e d
  exact (AtlasHeat.chain ((show ContDiffAt ℝ 3 g y.2 from d).differentiableAt (by simp)) e i).symm

theorem First.comp (k : Fraction α) (h : ContDiffAt ℝ 3 g z.2)
    (q : First T α F (change g z)) : First T α (fun y => F (change g y)) z := by
  have p := h.of_le (show (1:WithTop ℕ∞) ≤ 3 by decide)
  refine ⟨?_,q.zero.comp p,q.half.comp h.continuousAt,fun i => ?_⟩
  · filter_upwards [(change_lim h.continuousAt).eventually q.near,
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd (h.eventually (by simp)))] with y e d
    exact DifferentiableAt.comp (f:=g) (g:=slice F y.1) _ e ((show ContDiffAt ℝ 3 g y.2 from d).differentiableAt (by simp))
  exact (Local.total fun j => ((q.one j).comp p).mul
    (Local.c1 k ((tangent_c h i j).of_le (by simp)))).congr (q.chain h i)

theorem Second.comp (k : Fraction α) (h : ContDiffAt ℝ 3 g z.2)
    (q : Second T α F (change g z)) : Second T α (fun y => F (change g y)) z := by
  refine ⟨?_,q.value.comp k h,fun i => ?_,q.time.comp (h.of_le (by decide))⟩
  · filter_upwards [(change_lim h.continuousAt).eventually q.smooth,
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd (h.eventually (by simp)))] with y e d
    exact e.comp ((show ContDiffAt ℝ 3 g y.2 from d).of_le (by decide))
  exact (First.total fun j => ((q.space j).comp k h).mul
    (First.c2 k (tangent_c h i j))).congr (q.value.chain h i)

end Ricci5.AtlasHeat
