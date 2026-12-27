import Ricci5.KummerEpochEquation
import Ricci5.KummerEpochPhase
import Ricci5.KummerRenderSolved

/-! # The covariant metric and cycle fields of a nonlinear solution -/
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

variable (s₀ : Solution L l)

open Balance
def input (A : Site) (z : Y) := (plate patch A.index).input (line s₀ z) (lateral z.2)

def chart (A : Site) : Render.Chart C2 (Fin 3) where
  frame := frame
  ξ := phase s₀
  R i z := ((plate patch A.index).pulse (line s₀ z) (lateral z.2)).vector i
  ref z := Data.field (input s₀ A z).base (input s₀ A z).dt
  g z := Data.field ((input s₀ A z).base + sample (perturb s₀ A) z)
    ((input s₀ A z).dt + decode (timeRate (stop L) (perturb s₀ A) z))
  D z := (input s₀ A z).ref
  B z := (input s₀ A z).inv (sample (perturb s₀ A) z)
  u := 0
  L := 0

theorem pulse (m : z ∈ region L A) : (chart s₀ A).P (stop L) z =
    (plate patch A.index).pulse (line s₀ z) (lateral z.2) := by
  have e := phase_data s₀ m
  unfold Render.Chart.P Render.pulse
  change Pulse.mk _ (fun i => ds 0 (phase s₀ i) z)
    (fun i => ds 0 (ds 0 (phase s₀ i)) z)
    (fun i => AtlasHeat.rate (stop L) (phase s₀ i) z) = _
  rw [show (fun i => ds 0 (phase s₀ i) z) = (line s₀ z).slope from funext fun i => (e i).2.1,
    show (fun i => ds 0 (ds 0 (phase s₀ i)) z) = (line s₀ z).bend from funext fun i => (e i).2.2.1,
    show (fun i => AtlasHeat.rate (stop L) (phase s₀ i) z) = (line s₀ z).speed from
      funext fun i => (e i).2.2.2]
  rfl

end Ricci5.Epoch
