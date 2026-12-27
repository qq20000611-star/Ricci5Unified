import Ricci5.KummerCliffCoefficients
import Ricci5.KummerCliffEscape

/-! # The exceptional divisor at a terminal zero of the matched scalar profile -/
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
open Outside (duration duration_pos)
open Epoch (input)
variable {θ : ℝ} {u : Space4}

def central (θ : ℝ) : Site := CapRead.site 0 false (arc_at θ).choose
def lifted (s₀ : Solution L l) := HeatGauge.field (law s₀ (central L.z)).m
def atCap (L : Kummer.Main.Setup) (t : ℝ) : Y := (t,eu (chartPoint L.z))
def phase (s₀ : Solution L l) (t : ℝ) := (Epoch.line s₀ (atCap L t)).value
def mass (s₀ : Solution L l) (t : ℝ) := Mark.scale (phase s₀ t)

theorem origin_mem : (0:C2) ∈ affineDomain := by
  change ‖(0:ℂ)‖ * (1+Complex.normSq 0) < coreRadius^2
  simpa using sq_pos_of_pos coreRadius_pos

theorem near_cap (L : Kummer.Main.Setup) (u : Space4) (d : encode.symm u ∈ affineDomain) :
    eu (insertSlice L.z u) ∈ BaseMetric.domain patch (central L.z) := by
  rw [side_coordinates]
  have c : flat (encode.symm u,L.z) ∈ (central L.z).chart.target :=
    CapRead.place 0 false d (arc_at L.z).choose_spec
  exact ⟨c,(central L.z).chart.map_target c,trivial⟩

theorem near_central (k : t ∈ Ioo 0 (stop L)) : atCap L t ∈ region L (central L.z) :=
  ⟨k,near_cap L 0 (by rw [map_zero]; exact origin_mem)⟩

theorem central_window (s₀ : Solution L l) :
    Channel.Window (Weld.atlas s₀) (lifted s₀) (fun _ => chartPoint L.z) := by
  filter_upwards [late L] with t k
  exact ⟨Weld.place s₀ (central L.z),⟨central L.z,rfl⟩,near_central k,EventuallyEq.rfl⟩

omit [FlatShape] in
theorem atCap_eq (L : Kummer.Main.Setup) (t : ℝ) : atCap L t = (t,flat (0,L.z)) := by
  rw [atCap,chartPoint,side_coordinates,map_zero]

theorem phase_eq (s₀ : Solution L l) (t : ℝ) :
    phase s₀ t = (Rhythm.line L l s₀.X (t+stop L) L.z).value := by
  rw [phase,atCap_eq,Epoch.line]
  simp only [height,flat.symm_apply_apply]

theorem profile (s₀ : Solution L l) (t : ℝ) (u : Space4) :
    Epoch.line s₀ (t,eu (insertSlice L.z u)) = Epoch.line s₀ (atCap L t) := by
  rw [atCap_eq,side_coordinates,Epoch.line,Epoch.line]
  simp only [height,flat.symm_apply_apply]

theorem phase_band (s₀ : Solution L l) (k : t ∈ Ioo 0 (stop L)) :
    Mark.Band (phase s₀ t) := Epoch.band s₀ (near_central k)

theorem mass_pos (s₀ : Solution L l) (k : t ∈ Ioo 0 (stop L)) :
    0 < mass s₀ t := (phase_band s₀ k).scale_pos

theorem nearby_at (m : (t,eu x) ∈ region L A) :
    ∀ᶠ y in 𝓝 x, (t,eu y) ∈ region L A := by
  have c : ContinuousAt (fun y => (t,eu y)) x := by fun_prop
  exact c.eventually ((Epoch.interior L A).openSet.eventually_mem m)

end Ricci5.Cliff
