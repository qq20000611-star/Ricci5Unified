import Ricci5.KummerCliffReflection

/-! # Regularity and exact normal symmetry at the cap centre -/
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

theorem bolt : (0:C2) ∈ affineDomain := by
  change ‖(0:ℂ)‖ * (1+Complex.normSq 0) < coreRadius^2
  simpa using sq_pos_of_pos coreRadius_pos

theorem axis_reflect (s₀ : Solution L l) (m : (t,0) ∈ region L tip)
    (i j : Fin 4) : ∀ᶠ r : ℝ in 𝓝 0,
    raw s₀ t ((-r) • Pi.single 0 1) i.succ j.succ =
    raw s₀ t (r • Pi.single 0 1) i.succ j.succ := by
  have k := (arc_at 0).choose.map.open_target.eventually_mem (arc_at 0).choose_spec
  have c : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [k,c.eventually k] with r h u
  have d (b : ℝ) (n : b ∈ (arc_at 0).choose.map.target) :
      (t,eu (b • Pi.single 0 1)) ∈ region L tip := by
    rw [axis_coordinates]
    exact ⟨m.1,on_tip bolt n⟩
  rw [raw,vertical s₀ (d (-r) u),vertical s₀ (d r h),axis_coordinates,axis_coordinates,
    phase_reflect s₀ m,tangent_slot s₀ bolt h u, lateral,lateral,
    flat.symm_apply_apply,flat.symm_apply_apply]

theorem mixed_zero (s₀ : Solution L l) (m : (t,0) ∈ region L tip)
    (i : Fin 4) (v : Space4) (n : encode.symm v ∈ affineDomain) :
    raw s₀ t (insertSlice 0 v) i.succ 0 = 0 := by
  have d : (t,eu (insertSlice 0 v)) ∈ region L tip := by
    rw [side_coordinates]
    exact ⟨m.1,on_tip n (arc_at 0).choose_spec⟩
  rw [raw,mixed s₀ d (by rw [side_coordinates]; exact at_zero s₀ m _),
    side_coordinates,mixed_slot s₀ n]

theorem reflected (s₀ : Solution L l) (m : (t,0) ∈ region L tip) : Mirror (raw s₀ t) := by
  refine ⟨axis_reflect s₀ m,fun i => ?_⟩
  filter_upwards [(affineDomain_open.preimage encode.symm.continuous).eventually_mem
    (show (0:Space4) ∈ encode.symm ⁻¹' affineDomain from by simpa using bolt)] with v n
  exact mixed_zero s₀ m i v n

theorem tangential (s₀ : Solution L l) (m : (t,0) ∈ region L tip) :
    Intrinsic.Tangential (raw s₀ t) 0 0 := by
  refine ⟨fun i j => ?_,fun i =>
    contDiffAt_const.congr_of_eventuallyEq ((reflected s₀ m).mixed i)⟩
  rw [insert_zero]
  exact vertical_diff s₀ m i j

end Ricci5.Cliff
