import Ricci5.KummerEpochDatum

/-! # First parabolic regularity of the corrected drift -/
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

variable (s₀ : Solution L l)

theorem drift (m : z ∈ region L A) (i : Ix) :
    (chart s₀ A).drift (stop L) i z =
      frame.l i (0 - velocity (datum (plate patch A.index) (param s₀ A z))) := by
  unfold Render.Chart.drift Render.velocity Render.actual
  rw [pulse s₀ m]
  apply congrArg (frame.l i)
  apply congrArg (fun r : Room => 0 - r)
  have h := velocity_eq (plate patch A.index) (line s₀ z) (lateral z.2)
    (ready s₀ m).sound.regular (live (perturb s₀ A) z)
  rw [show decoder (live (perturb s₀ A) z) = (sample (perturb s₀ A) z).val from
    (Canvas.sample_val _ _).symm] at h
  exact h

theorem rate (m : z ∈ region L A) (i : Ix) :
    AtlasHeat.First (stop L) L.p.α ((chart s₀ A).drift (stop L) i) z := by
  have k := velocity_smooth.contDiffAt.comp _ (data_smooth s₀ m)
  have g := (frame.l i).contDiff.contDiffAt.comp _
    ((contDiffAt_const (c:=(0:Room))).sub k)
  apply (regular_first s₀ m g).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((interior L A).openSet.mem_nhds m)]
    with y l using (drift s₀ l i).symm

end Ricci5.Epoch
