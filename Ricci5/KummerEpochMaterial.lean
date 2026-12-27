import Ricci5.KummerEpochMotion
import Ricci5.KummerEpochJet

/-! # Local chain rule for vector and covariant material data -/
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

def position (z : Y) := ((line s₀ z).value,lateral z.2)
def evaluate (f : Spin × C2 → W₀) (z : Y) := data f (line s₀ z) (lateral z.2)

theorem place_rate (m : z ∈ region L A) (i : Ix) :
    HasDerivAt (fun t => position s₀ (slide i t z))
      (push (line s₀ z).slope (frame.e i)) 0 :=
  (motion s₀ m i).1.prodMk (side_step i z)

theorem material (m : z ∈ region L A)
    (d : ∀ y ∈ region L A, ContDiffAt ℝ ∞ f (position s₀ y)) :
    Material frame (evaluate s₀ f) z := by
  have g := d z m
  have a := (g.differentiableAt (by simp)).hasFDerivAt
  constructor
  · intro i
    change HasDerivAt _ (Pencil.first f (line s₀ z) (lateral z.2) (frame.e i)) _
    rw [first_eq g]
    have e := a.comp_hasDerivAt_of_eq _ (place_rate s₀ m i) (by simp)
    exact e
  · intro i
    change HasDerivAt _ (Pencil.second f (line s₀ z) (lateral z.2) (frame.e i)) _
    rw [second_eq g]
    have t := (place_rate s₀ m i).prodMk (motion s₀ m i).2
    have e := (lift_diff g).hasFDerivAt.comp_hasDerivAt_of_eq _ t (by simp [position])
    apply e.congr_of_eventuallyEq
    filter_upwards [(Render.tends i z).eventually ((interior L A).openSet.eventually_mem m)]
      with t l using first_eq (d _ l)
  have h := (time_motion s₀ m).prodMk (hasDerivAt_const z.1 (lateral z.2))
  exact a.comp_hasDerivAt_of_eq _ h rfl

end Ricci5.Epoch
