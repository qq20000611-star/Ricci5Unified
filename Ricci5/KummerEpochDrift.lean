import Ricci5.KummerB4SharpSmooth
import Ricci5.KummerEpochSlope
import Ricci5.KummerEpochValue

/-! # Drift as an algebraic expression in two first-order jets -/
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

open Kummer.Residual (Shift)
abbrev DriftData := Jet Room × Shift C2 × Sharp Room × Sharp Room

def velocity (x : DriftData) : Room :=
  Balance.Adjust.velocity frame (x.2.1.sharp x.2.2.2) (x.2.1.sharp x.2.2.1)
    (x.2.1.coord x.1).d

omit [FlatShape] in
theorem velocity_smooth : ContDiff ℝ ∞ velocity := by
  have f : ContDiff ℝ ∞ (fun x : DriftData => x.1) := contDiff_fst
  have g : ContDiff ℝ ∞ (fun x : DriftData => x.2.1) := contDiff_snd.fst
  have d : ContDiff ℝ ∞ (fun x : DriftData => x.2.2.1) := contDiff_snd.snd.fst
  have a : ContDiff ℝ ∞ (fun x : DriftData => x.2.2.2) := contDiff_snd.snd.snd
  exact Residual.smooth_Frame_trace frame (Residual.smooth_Shift_sharp g a)
    (Residual.smooth_christ (Residual.smooth_Shift_sharp g d)
      (Residual.smooth_Jet_d (Residual.smooth_Shift_coord g f)))


end Ricci5.Epoch
