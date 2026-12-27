import Ricci5.KummerCylinderTicks

/-! # Equality on a common neighborhood and stability under spatial differentiation -/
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

theorem joint_local {P : I → Y → Prop} (a : ∀ᶠ v in joint l T z, P v.1 v.2) :
    ∀ᶠ v in joint l T z, ∀ᶠ y in 𝓝[slab T] v.2, P v.1 y := by
  obtain ⟨A,m,B,d,h⟩ := Filter.mem_prod_iff.mp a
  filter_upwards [joint_fst.eventually m,joint_snd.eventually
    (eventually_eventually_nhdsWithin.mpr d)] with v i j
  exact j.mono fun y k => @h (v.1,y) ⟨i,k⟩

theorem joint_space (e : ∀ᶠ v in joint l T z, f v.1 v.2 = g v.1 v.2) :
    ∀ᶠ v in joint l T z, slice (f v.1) v.2.1 =ᶠ[𝓝 v.2.2] slice (g v.1) v.2.1 := by
  filter_upwards [joint_local (P:=fun i y => f i y = g i y) e,joint_snd.eventually self_mem_nhdsWithin] with v k h
  exact (same_spatial k).self_of_nhdsWithin h

theorem TimeControl.congr (a : TimeControl l T α f z)
    (e : ∀ᶠ v in joint l T z, f v.1 v.2 = g v.1 v.2) : TimeControl l T α g z := by
  obtain ⟨r,p,d,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (a.cell.and (joint_cell e))).exists
  refine ⟨_,cell_mem p,r,p.le,?_⟩
  filter_upwards [d,h] with n m q
  exact ⟨fun y b => (q y b) ▸ m.1 y b,
    fun y j x k _ u t l => by rw [←q y j,←q x k]; exact m.2 j k u t l⟩

theorem FirstBound.congr (a : FirstBound l T α f z)
    (e : ∀ᶠ v in joint l T z, f v.1 v.2 = g v.1 v.2) : FirstBound l T α g z := by
  refine ⟨?_,a.value.congr e,a.time.congr e,fun i => (a.first i).congr ?_⟩
  · filter_upwards [a.spatial,joint_space e] with v h k using h.congr_of_eventuallyEq k.symm
  filter_upwards [joint_space e] with v k using dx_congr k i

end Ricci5.Cylinder
