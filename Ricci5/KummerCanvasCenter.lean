import Ricci5.KummerCanvasFibre

/-! # Recentering a spatial jet at a chosen axial origin -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

def recenter (o : ℝ) (p : Room) : Room := p + (o,0)
@[simp] theorem center (o : ℝ) (x : C2) : recenter o (0,x) = (o,x) :=
  Prod.ext (zero_add _) (add_zero _)

theorem offset {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Room → A} (m : DifferentiableAt ℝ f (recenter o p)) :
    fderiv ℝ (fun z => f (recenter o z)) p = fderiv ℝ f (recenter o p) :=
  (m.hasFDerivAt.comp p ((hasFDerivAt_id p).add_const (o,0))).fderiv

theorem offset_spatial {f : Room → Form Room} (m : ContDiffAt ℝ 2 f (recenter o p)) :
    spatial (fun z => f (recenter o z)) p = spatial f (recenter o p) := by
  have d : ContinuousAt (recenter o) p := by unfold recenter; fun_prop
  have e : fderiv ℝ (fun z => f (recenter o z)) =ᶠ[𝓝 p]
      fun z => fderiv ℝ f (recenter o z) := by
    filter_upwards [d.eventually (m.eventually (by simp))] with y k
    exact offset (k.differentiableAt (by norm_num))
  have a : ContDiffAt ℝ 1 (fderiv ℝ f) (recenter o p) := m.fderiv_right (by norm_num)
  exact Prod.ext rfl (Prod.ext e.eq_of_nhds (e.fderiv_eq.trans (offset
    (a.differentiableAt one_ne_zero))))

def point (o : ℝ) (p : Room) : E := placed (recenter o p)

theorem point_apply (o : ℝ) (p : Room) : point o p = flat (p.2,p.1+o) := by
  simp [point,recenter,BaseMetric.placed_apply]

@[simp] theorem point_zero (o : ℝ) (x : C2) : point o (0,x) = flat (x,o) := by
  simp [point_apply]

theorem point_center (x : E) : point (height x) (0,lateral x) = x := by
  rw [point_zero,BaseMetric.split]

theorem point_smooth (o : ℝ) : ContDiff ℝ ∞ (point o) := by unfold point recenter; fun_prop

theorem point_deriv (o : ℝ) (p : Room) :
    HasFDerivAt (point o) placed.toContinuousLinearMap p :=
  placed.hasFDerivAt.comp p ((hasFDerivAt_id p).add_const (o,0))

end Ricci5.Canvas
