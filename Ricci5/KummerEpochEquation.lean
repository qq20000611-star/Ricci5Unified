import Ricci5.KummerEpochData

/-! # The evolution equation on the translated time interval -/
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

open MomentFlow (raw)
open MatchFlow (frozen)

theorem spin (m : z ∈ region L A) :
    raw L l s₀.X (z.1+stop L) (A.chart.symm z.2).2 = (line s₀ z).value := by
  rw [← Rhythm.value,show (A.chart.symm z.2).2 = Circle.exp (height z.2) by rw [A.back]; rfl,
    Rhythm.read s₀.mem (active m)]
  rfl

theorem equation (m : z ∈ region L A) :
    ProductAtlas.heat (stop L) (perturb s₀ A) (layer (frozen A (line s₀ z).value))
      (raise (frozen A (line s₀ z).value)) z =
        output (plate patch A.index) (line s₀ z) (perturb s₀ A) z := by
  have q := s₀.equation _ (late m) A (A.chart.symm z.2) (A.chart.map_target m.2.1)
  rw [A.chart.right_inv m.2.1,spin s₀ m] at q
  have r := Rhythm.formula s₀.prepared s₀.safe s₀.mem s₀.bound (active m) m.2
  unfold ProductAtlas.heat
  rw [temporal s₀ m]
  exact q.trans r

theorem flow (m : z ∈ region L A) (x y : Room) :
    let G := (plate patch A.index).input (line s₀ z) (lateral z.2)
    decode (timeRate (stop L) (perturb s₀ A) z) x y +
      G.flow frame (sample (perturb s₀ A) z) x y = 0 :=
  MatchFlow.flow L.p.holder (positive L) ((interior L A).slabSet m) m.2
    (band s₀ m) (ready s₀ m) (equation s₀ m) x y

end Ricci5.Epoch
