import Ricci5.KummerA1MovingGauge

/-! # Exact affine dependence on the arclength at fixed time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

theorem constant_trace (f : Smooth (cyl S T L) F)
    (v : EqOn (X 0 F) (fun _ => 0) (cyl S T L)) (e : z ∈ cyl S T L) :
    F (axis z) = F (center z) := by
  have k : EqOn (X 0 (F ∘ axis)) (fun _ => 0) (cyl S T L) :=
    fun _ w => (trace_pd (Or.inl rfl) f w).trans (v (axis_in w))
  have b := (trace_axial _ _).pinned f.axis k e
  simpa [center] using b

theorem affine_trace (f : Smooth (cyl S T L) F) (g : Smooth (cyl S T L) H)
    (j : EqOn (X 0 F) H (cyl S T L))
    (v : EqOn (X 0 H) (fun _ => 0) (cyl S T L)) (e : z ∈ cyl S T L) :
    F (axis z) - F (center z) = sp 0 z * H (center z) := by
  have s := smooth_sp (cyl S T L) 0
  have l : EqOn (X 0 (F - sp 0 * H)) (fun _ => 0) (cyl S T L) := by
    intro y w
    have t := f.psub (s.mul g) (some 0) w
    rw [Pi.sub_apply,s.pmul g _ w,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,pd_sp] at t
    refine t.trans ?_
    change X 0 F y - (unit (some 0) 0 * H y + sp 0 y * X 0 H y) = 0
    simp [j w,v w,unit]
  have t := constant_trace (f.sub (s.mul g)) l e
  rw [Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,constant_trace g v e,
    sp_axis,show sp 0 (center z)=0 by simp [sp,center,pin],zero_mul,sub_zero] at t
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp t)

theorem rotated_smooth (h : SM D A) : SM D (rotated A) :=
  (h.tr.mm_reg (fixed_smooth _)).mm_reg h

end Sharp

end Ricci5.Kummer.AxisChart
