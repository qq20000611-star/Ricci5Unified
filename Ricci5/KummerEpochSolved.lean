import Ricci5.KummerEpochCorrected
import Ricci5.KummerEpochOperator

/-! # The actual solution generates locally smoothable laws -/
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

theorem chart_regular (m : z ∈ region L A) :
    (chart s₀ A).Regular (stop L) L.p.α z := by
  have k := (ready s₀ m).valid
  refine ⟨axial,axes s₀,column s₀ m,symmetric s₀ m,reference s₀ m,total s₀ m,
    k.metric,k.total,?_,coeff s₀ m,fun i => (phase_data s₀ m i).1,cycle s₀ m,
    dual s₀ m,rate s₀ m⟩
  intro i
  exact hasDerivAt_const _ _

def law (A : Site) : Channel.Law := (chart s₀ A).system (stop L)

theorem solved (A : Site) : Channel.Solved (stop L) L.p.α (law s₀ A) (region L A) :=
  Render.Chart.solved (C:=chart s₀ A) (interior L A) (fun _ => chart_regular s₀)
    (fun _ => operator s₀)

end Ricci5.Epoch
