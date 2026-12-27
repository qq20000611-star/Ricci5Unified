import Ricci5.KummerA2AxisLimit

/-! # Zero lower jets and actual order-three derivatives at an axis point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Removable (T : ℝ) (V : Tower) (z : Y) : Prop where
  peano : Peano T V z
  zero : ∀ w, degree w ≤ 2 → V w z = 0
  continuous : ∀ w, degree w ≤ 2 → ContinuousWithinAt (V w) (slab T) z
  frechet : ∀ w, degree w = 2 →
    HasFDerivAt (fun x => V w (z.1,x)) (0 : E →L[ℝ] ℝ) z.2
  temporal : ∀ w, degree w = 1 →
    HasDerivWithinAt (fun t => V w (t,z.2)) 0 (Icc 0 T) z.1

variable {V : Tower} {T : ℝ} {z : Y}

theorem Removable.spatial (v : Removable T V z) (t : z ∈ slab T)
    (w : Word) (j : degree w = 2) (i : Ix) :
    HasDerivAt (fun u => V w (line z (dir (some i)) u)) 0 0 :=
  v.peano.spatial t j (v.zero _ j.le) i

variable {r : Radius} {a θ M B : ℝ} {F : Field}

theorem Weighted.removable (f : Weighted r T a θ M F) (d : 0 < B) (k : T ≤ B^2)
    (x : z ∈ r.axis) (t : z ∈ slab T) : Removable T (rest r B F) z := by
  have p := f.peano d k x
  have j := f.rest_axis d x (t.2.trans k)
  refine ⟨p,fun w _ => j w,fun w e => p.cont e (j w),
    fun w e => p.frechet t e (j w),?_⟩
  intro w _
  exact (hasDerivAt_const z.1 (0:ℝ)).hasDerivWithinAt.congr
    (fun s h => f.rest_axis (z:=(s,z.2)) d x (h.2.trans k) w) (j w)

end Ricci5.Kummer.AxisHeat
