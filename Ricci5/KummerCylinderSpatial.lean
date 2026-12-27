import Ricci5.KummerCylinderTransfer

/-! # Commuting the limit with the coordinate derivatives -/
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

theorem space_slice (h : z ∈ slab T) :
    Tendsto (fun x => (z.1,x)) (𝓝 z.2) (𝓝[slab T] z) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuousAt_const.prodMk_nhds continuousAt_id,
    Eventually.of_forall fun _ => h⟩

theorem grad_fderiv (F : Field) (z : Y) :
    grad (fun i => ds i F z) = fderiv ℝ (slice F z.1) z.2 := by
  ext x
  rw [grad_apply]
  exact (vec_expand _ _).symm

theorem space_limit [l.NeBot] (m : z ∈ slab T)
    (a : ∀ᶠ w in joint l T z, SpatialAt (f w.1) w.2)
    (c : ∀ᶠ y in 𝓝[slab T] z, Converges l T f F y)
    {b : Ix → Field} (e : ∀ i, Converges l T (fun n => ds i (f n)) (b i) z) :
    HasFDerivAt (slice F z.1) (grad (fun i => b i z)) z.2 := by
  let d := fun n x => grad (fun i => ds i (f n) (z.1,x))
  have t := (space_slice m).mono_left (nhdsWithin_le_nhds (s:=univ))
  have u := (show Tendsto id l l from tendsto_id).prodMap t
  rw [←hasFDerivWithinAt_univ]
  refine derivative_limit (l:=l) (d:=d) (u:=fun n => slice (f n) z.1) (mem_univ _) convex_univ ?_ ?_ ?_
  · filter_upwards [t.eventually c] with y j using j.point m
  · filter_upwards [u.eventually a] with w j
    dsimp [d]
    rw [grad_fderiv]
    exact DifferentiableAt.hasFDerivAt j |>.hasFDerivWithinAt
  unfold Function.uncurry d grad
  exact tendsto_finsetSum _ (fun i _ => ((Filter.Tendsto.comp (e i) u).smul tendsto_const_nhds))

theorem ds_limit (m : z ∈ slab T)
    (a : ∀ᶠ w in joint p T z, SpatialAt (f w.1) w.2)
    (c : Controlled p T β f z) (d : 0 < β)
    (e : ∀ i, Controlled p T α (fun n => ds i (f n)) z) (r : 0 < α) :
    SpatialAt (limit p f) z ∧ ∀ i, ds i (limit p f) z = limit p (fun n => ds i (f n)) z := by
  have h := space_limit m a (F:=limit p f) (b:=fun i => limit p (fun n => ds i (f n)))
    (show ∀ᶠ y in 𝓝[slab T] z, Converges p T f (limit p f) y from by
      filter_upwards [c.around,self_mem_nhdsWithin] with y v b using v.converges b d)
    (fun i => (e i).converges m r)
  exact ⟨h.differentiableAt,fun i => by rw [ds,h.fderiv,grad_e]⟩

end Ricci5.Cylinder
