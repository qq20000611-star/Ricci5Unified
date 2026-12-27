import Ricci5.KummerCylinderTransfer

/-! # Passing to a derivative on the closed time interval -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {p : Ultrafilter I} {β : ℝ}

theorem time_slice (z : Y) (T : ℝ) :
    Tendsto (fun t => (t,z.2)) (𝓝[Icc 0 T] z.1) (𝓝[slab T] z) :=
  (show ContinuousAt (fun t => (t,z.2)) z.1 from
    continuousAt_id.prodMk_nhds continuousAt_const).continuousWithinAt.tendsto_nhdsWithin
      (fun _ x => x)

theorem rate_limit (m : z ∈ slab T) (v : 0 < T)
    (a : ∀ᶠ w in joint p T z, Smooth T (f w.1) w.2)
    (c : Controlled p T β f z) 
    (e : Controlled p T α (fun n => rate T (f n)) z) (r : 0 < α) :
    DifferentiableWithinAt ℝ (fun t => limit p f (t,z.2)) (Icc 0 T) z.1 ∧
    rate T (limit p f) z = limit p (fun n => rate T (f n)) z := by
  have t := time_slice z T
  have u := (show Tendsto id (p : Filter I) p from tendsto_id).prodMap t
  let D := fun n s => ContinuousLinearMap.toSpanSingleton ℝ (rate T (f n) (s,z.2))
  suffices h : HasDerivWithinAt (fun t => limit p f (t,z.2))
      (limit p (fun n => rate T (f n)) z) (Icc 0 T) z.1 from
    ⟨h.differentiableWithinAt,h.derivWithin (uniqueDiffOn_Icc v _ m)⟩
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine derivative_limit (l:=p) (d:=D) (u:=fun n t => f n (t,z.2)) m (convex_Icc _ _) ?_ ?_ ?_
  · filter_upwards [t.eventually c.around,self_mem_nhdsWithin] with y j x using j.point x
  · filter_upwards [u.eventually a] with w j using j.time.hasDerivWithinAt.hasFDerivWithinAt
  have y := (Filter.Tendsto.comp (e.converges m r) u)
  have b (x : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ x = x • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [mul_comm]
  unfold Function.uncurry D
  simp_rw [b]
  exact y.smul tendsto_const_nhds

end Ricci5.Cylinder
