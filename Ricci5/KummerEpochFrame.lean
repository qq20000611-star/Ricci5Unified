import Ricci5.KummerEpochChart

/-! # The standard axes in the moving frame -/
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
theorem axial : Axial frame := by
  constructor
  · intro i j
    change tangent (tangent.symm (Spatial.unit j)) i = _
    rw [tangent.apply_symm_apply]
    simp [Spatial.unit,Pi.single_apply]
  · exact ContinuousLinearMap.ext fun _ => rfl

omit [FlatShape] in
theorem step (i : Ix) : placed.symm (e i) = frame.e i := by
  rw [← HeatGauge.eu_axis i]
  change tangent.symm (eu.symm (eu _)) = _
  rw [eu.symm_apply_apply]
  rfl

omit [FlatShape] in
theorem step_axis (i : Ix) : (frame.e i).1 = if i=0 then 1 else 0 := by
  have l := axial.basis 0 i
  rw [axial.axis] at l
  exact l.trans (by simp only [@eq_comm _ 0 i])

omit [FlatShape] in
theorem room_step (i : Ix) (z : Y) (t : ℝ) :
    placed.symm (slide i t z).2 = placed.symm z.2 + t • frame.e i := by
  unfold Upgrade.slide
  rw [map_add,map_smul,step]

omit [FlatShape] in
theorem side_step (i : Ix) (z : Y) :
    HasDerivAt (fun t => lateral (slide i t z).2) (frame.e i).2 0 := by
  change HasDerivAt (fun t => (placed.symm (slide i t z).2).2) _ _
  simp only [room_step,Prod.snd_add]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (frame.e i).2).const_add (placed.symm z.2).2

end Ricci5.Epoch
