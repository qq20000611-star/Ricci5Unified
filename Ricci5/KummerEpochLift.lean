import Ricci5.KummerEpochParameters

/-! # Smooth dependence of the first derivative on the slope -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Balance (Data Axial)
open Render (Material)
open Upgrade (slide)
open Pencil (along first second ticks data)
variable {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] {f : Spin × C2 → W₀}

omit [FlatShape] in
theorem lift_smooth (g : ContDiffAt ℝ ∞ f (u.value,x)) :
    ContDiffAt ℝ ∞ (lift f) ((u.value,x),u.slope) := by
  have d : ContDiffAt ℝ ∞ (fderiv ℝ f) (u.value,x) :=
    g.fderiv_right (m:=∞) (by simp)
  have e : ContDiffAt ℝ ∞ (fun a : Args => fderiv ℝ f a.1) ((u.value,x),u.slope) :=
    d.comp (f:=Prod.fst) ((u.value,x),u.slope) contDiffAt_fst
  have h : push = fun b => (ContinuousLinearMap.inl ℝ Spin C2).comp
        ((Residual.q (X:=C2)).smulRight b) +
      (ContinuousLinearMap.inr ℝ Spin C2).comp (ContinuousLinearMap.snd ℝ ℝ C2) := by
    funext b
    apply ContinuousLinearMap.ext
    intro p
    simp [push]
  unfold lift
  rw [h]
  fun_prop

def transfer (p : Param) : Args := (p.1.1,p.2)

omit [FlatShape] in
theorem descend (g : ContDiffAt ℝ ∞ f (u.value,x)) :
    ContDiffAt ℝ ∞ (fun a : Param => lift f (a.1.1,a.2)) (((u.value,x),h),u.slope) :=
  (lift_smooth g).comp (((u.value,x),h),u.slope) (f:=transfer)
    (show ContDiffAt ℝ ∞ transfer _ from (contDiffAt_fst.fst.prodMk contDiffAt_snd))

end Ricci5.Epoch
