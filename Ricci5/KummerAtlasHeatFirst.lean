import Ricci5.KummerAtlasHeatHalf

/-! # Parabolic first order regularity as a germ on the slab -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def SpatialAt (F : Field) (z : Y) := DifferentiableAt ℝ (slice F z.1) z.2

structure First (T α : ℝ) (F : Field) (z : Y) : Prop where
  near : ∀ᶠ y in 𝓝[slab T] z, SpatialAt F y
  zero : Local T α F z
  half : Half T α F z
  one : ∀ i, Local T α (ds i F) z

structure Second (T α : ℝ) (F : Field) (z : Y) : Prop where
  smooth : ∀ᶠ y in 𝓝[slab T] z, Smooth T F y
  value : First T α F z
  space : ∀ i, First T α (ds i F) z
  time : Local T α (rate T F) z

theorem same_spatial (h : F =ᶠ[𝓝[slab T] z] G) :
    ∀ᶠ y in 𝓝[slab T] z, slice F y.1 =ᶠ[𝓝 y.2] slice G y.1 := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr h,self_mem_nhdsWithin] with y q n
  have c : ContinuousAt (fun x => (y.1,x)) y.2 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have a : Tendsto (fun x => (y.1,x)) (𝓝 y.2) (𝓝[slab T] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨c,Eventually.of_forall fun _ => n⟩
  exact (show F =ᶠ[𝓝[slab T] y] G from q).comp_tendsto a

theorem same_diff (h : F =ᶠ[𝓝[slab T] z] G) (i : Ix) :
    ds i F =ᶠ[𝓝[slab T] z] ds i G := by
  filter_upwards [same_spatial h] with y q
  rw [ds,ds,q.fderiv_eq]

namespace First

theorem const (c : ℝ) : First T α (fun _ => c) z := by
  refine ⟨Eventually.of_forall fun _ => differentiableAt_const _,Local.const _,Half.const _,fun i => ?_⟩
  apply (Local.const 0).congr
  filter_upwards with y
  simp [ds,show slice (fun _ => c) y.1 = (fun _ => c) from rfl]

variable (a : First T α F z) (b : First T α G z)
include a

theorem congr (h : F =ᶠ[𝓝[slab T] z] G) : First T α G z := by
  refine ⟨?_,a.zero.congr h,a.half.congr h,fun i => (a.one i).congr (same_diff h i)⟩
  filter_upwards [same_spatial h,a.near] with y e r
  exact (show DifferentiableAt ℝ _ _ from r).congr_of_eventuallyEq e.symm

include b

theorem add : First T α (fun y => F y+G y) z := by
  refine ⟨?_,a.zero.add b.zero,a.half.add b.half,fun i => ?_⟩
  · filter_upwards [a.near,b.near] with y f g using DifferentiableAt.add f g
  apply ((a.one i).add (b.one i)).congr
  filter_upwards [a.near,b.near] with y f g using (dx_add f g i).symm

theorem mul : First T α (fun y => F y*G y) z := by
  refine ⟨?_,a.zero.mul b.zero,a.half.mul b.half,fun i => ?_⟩
  · filter_upwards [a.near,b.near] with y f g using DifferentiableAt.mul f g
  apply (((a.one i).mul b.zero).add (a.zero.mul (b.one i))).congr
  filter_upwards [a.near,b.near] with y f g using (dx_mul f g i).symm

end First

end Ricci5.AtlasHeat
