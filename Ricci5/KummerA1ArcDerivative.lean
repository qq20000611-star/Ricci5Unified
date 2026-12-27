import Ricci5.KummerA1Arc

/-! # Exact inverse derivatives including the anchor-dependent time drift -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


def atZ (Z F : Scalar) : Scalar := F ∘ lift (axMap Z)

theorem Smooth.pinMap {D : Set Y} (f : Smooth D Z) : smoothMap D (axMap Z) :=
  fun z j => (f z j).smul (contDiffAt_const (c:=e 0))

theorem pin_chain {D D' : Set Y} (f : Smooth D' F) (v : Smooth D Z)
    (m : MapsTo (lift (axMap Z)) D D') (i : Dir) (j : z ∈ D) :
    pd i (atZ Z F) z = clockUnit i * atZ Z (Dt F) z + pd i Z z * atZ Z (X 0 F) z := by
  apply (f.compose v.pinMap m).read _ j
  exact axis_curve (f.diff (m j)) (clock_along z i) (v.along i j) (by simp; rfl)

theorem atZ_axial {D : Set Y} (f : Axial D Z) (G : Scalar) : Axial D (atZ Z G) := by
  intro z e
  have r : Z z = Z (axis z) := f e
  simp [atZ,lift,axMap,r,axis]

theorem Arc.diff (g : Arc S T R L q Z) (i : Dir) (j : z ∈ cyl S T L) :
    unit i 0 = clockUnit i * atZ Z (prim (Dt q)) z + pd i Z z * atZ Z q z := by
  have e : EqOn (sp 0) (atZ Z (prim q)) (cyl S T L) := fun _ p => (g.eqn _ p).symm
  have h := pd_congr e i j
  rw [pd_sp,pin_chain g.base.prim g.smooth g.maps _ j] at h
  dsimp only at h
  rw [h,atZ,atZ,Function.comp_apply,Function.comp_apply,g.base.prim_dt (g.maps j),
    g.base.prim_x (g.maps j),Function.comp_apply]
  show _ + _ * q (axis (pin z.1 (Z z))) = _
  rw [pin_axis]; rfl

theorem Arc.pos_q (g : Arc S T R L q Z) : Positive (cyl S T L) (atZ Z q) := by
  obtain ⟨m,h,b⟩ := g.pos
  exact ⟨m,h,fun _ j => b _ (g.maps j)⟩

theorem Arc.dx (g : Arc S T R L q Z) :
    EqOn (X 0 Z) (atZ Z q)⁻¹ (cyl S T L) := by
  intro z e
  have r := g.diff (some 0) e
  simp [unit,clockUnit] at r
  exact (eq_inv_of_mul_eq_one_left r.symm)

theorem Arc.dt (g : Arc S T R L q Z) :
    EqOn (Dt Z) (-(atZ Z (prim (Dt q))) / atZ Z q) (cyl S T L) := by
  intro z e
  have r := g.diff none e
  simp [unit,clockUnit] at r
  rw [Pi.div_apply,Pi.neg_apply,eq_div_iff (g.pos_q.pos e).ne',Dt]
  linarith

end Ricci5.Kummer.AxisChart
