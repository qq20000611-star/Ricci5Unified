import Ricci5.KummerCanvasGlobal

/-! # Transport of the atlas computation by translations and reflection -/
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
    {p q : Room} {x y : C2} {M N : Form Room} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}
variable [FlatShape] {A B : Site} {P Q : FiveManifold} {U F : Tensor}
    {i : ChartIndex} {S : ℝ}

def parity (g : G) : ℝ := if g.toAdd.2 = 0 then 1 else -1

omit [FlatShape] in
theorem parity_sq (g : G) : parity g ^ 2 = 1 := by unfold parity; split <;> norm_num

omit [FlatShape] in
theorem parity_angle (g : G) (t : ℝ) : angle g t = parity g*t := by
  by_cases e : g.toAdd.2 = 0 <;> simp [angle,parity,e]

omit [FlatShape] in
theorem mirror_bridge (g : G) (a : E) : Bridge (slide g a) (parity g) id := by
  refine ⟨parity_sq g,contDiffAt_id,Eventually.of_forall fun p => ?_⟩
  change turn g (point _ p) = point (height (turn g a)) _
  have h : height (turn g a) = angle g (height a) := by
    conv => lhs; rw [←BaseMetric.split a,turn_flat,height,flat.symm_apply_apply]
  rw [h,point_apply,point_apply,turn_flat,map_add,parity_angle g p.1]
  rfl

theorem shift (S : ℝ) (A : Site) (g : G) : plate S (A.moved g).index = plate S A.index := by
  change plate S (A.index.shifted _) = _
  cases A.index <;> rfl

omit [FlatShape] in
theorem identity (H : Sheet C2) (b : Spin) (x : C2) : Mount.Fits H H id b x := by
  refine ⟨contDiffAt_id,Eventually.of_forall fun p y z => ?_,Eventually.of_forall fun p w => ?_⟩
  all_goals simp

end Ricci5.Canvas
