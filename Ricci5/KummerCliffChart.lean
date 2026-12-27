import Ricci5.KummerCliffActual
import Ricci5.KummerCliffCurve
import Ricci5.KummerCapLensRegular

/-! # A fixed cap chart containing the collapsing exceptional sphere -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}

def tip : Site := CapRead.site 0 false (arc_at 0).choose

def raw (s₀ : Solution L l) := HeatGauge.field (law s₀ tip).m

theorem on_tip (m : p ∈ affineDomain) (h : r ∈ (arc_at 0).choose.map.target) :
    flat (p,r) ∈ BaseMetric.domain patch tip := by
  have y : flat (p,r) ∈ tip.chart.target := CapRead.place 0 false m h
  exact ⟨y,tip.chart.map_target y,trivial⟩

theorem center (t₀ : t ∈ Ioo 0 (stop L)) : (t,0) ∈ region L tip := by
  refine ⟨t₀,?_⟩
  have a : (0:C2) ∈ affineDomain := by
    change ‖(0:ℂ)‖ * (1+Complex.normSq 0) < coreRadius^2
    simpa using sq_pos_of_pos coreRadius_pos
  rw [← map_zero flat]
  exact on_tip a (arc_at 0).choose_spec

omit [FlatShape] in
theorem late (L : Kummer.Main.Setup) : ∀ᶠ t in 𝓝[<] stop L, t ∈ Ioo 0 (stop L) :=
  Ioo_mem_nhdsLT (Epoch.positive L)

theorem window (s₀ : Solution L l) : Channel.Window (Weld.atlas s₀) (raw s₀) (fun _ => 0) := by
  filter_upwards [late L] with t d
  refine ⟨Weld.place s₀ tip,⟨tip,rfl⟩,?_,EventuallyEq.rfl⟩
  change (t,eu 0) ∈ region L tip
  rw [map_zero]
  exact center d

omit [FlatShape] in
theorem canonical_side (i : Fin 4) : frame.e i.succ = (0,basis i) := by
  fin_cases i <;> rfl

omit [FlatShape] in
theorem canonical_axis : frame.e 0 = (1,0) := by rfl

omit [FlatShape] in
theorem side_coordinates (r : ℝ) (p : Space4) :
    eu (insertSlice r p) = flat (encode.symm p,r) := by
  apply eu.injective.eq_iff.mpr
  funext i
  fin_cases i <;> rfl

omit [FlatShape] in
theorem height_raw (x : Space5) : height (eu x) = x 0 := rfl

omit [FlatShape] in
theorem axis_coordinates (r : ℝ) :
    eu (r • (Pi.single 0 1 : Space5)) = flat (0,r) := by
  rw [map_smul,show eu (Pi.single 0 1 : Space5) = flat (0,1) by
    apply eu.injective.eq_iff.mpr
    funext i
    fin_cases i <;> rfl,←map_smul]
  simp

theorem nearby (m : (t,0) ∈ region L A) : ∀ᶠ x in 𝓝 (0:Space5), (t,eu x) ∈ region L A := by
  have c : ContinuousAt (fun x => (t,eu x)) 0 := by fun_prop
  exact c.eventually ((Epoch.interior L A).openSet.eventually_mem (by simpa using m))

end Ricci5.Cliff
