import Ricci5.KummerSafetyCenter

/-! # Stability of the spatial metric in the finite-dimensional fibre -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}

open HeatGauge (eu)
open Kummer.Residual (Form)
omit [FlatShape]

theorem build_add (h k : Fibre) : build (h+k) = build h + build k := by
  apply Spatial.ext
  intro i
  apply Spatial.ext
  intro j
  rw [add_apply,add_apply,build_unit,build_unit,build_unit]
  rfl

theorem build_zero : build 0 = 0 := by
  simpa using build_add 0 0

theorem positive_iff {h : Fibre} : Pencil.Positive (build h) ↔ Definite h := by
  constructor
  · intro m x e
    exact m (eu.symm x) ((map_ne_zero_iff _ eu.symm.injective).mpr e)
  intro m y e
  have g := m (eu y) ((map_ne_zero_iff _ eu.injective).mpr e)
  change 0 < build h (eu.symm (eu y)) (eu.symm (eu y)) at g
  rwa [eu.symm_apply_apply] at g

theorem base (f : E → Fibre) (x : E) :
    (Horizon.pair f x).1.val = build (f x) := by
  change build (f (eu (eu.symm x))) = _
  rw [eu.apply_symm_apply]

theorem stable {g k : I → Fibre} {m : Form Space5}
    (b : Tendsto (fun i => build (g i)) d (𝓝 m))
    (h : Pencil.Positive m) (w : Tendsto k d (𝓝 0)) :
    ∀ᶠ i in d, Definite (g i + k i) := by
  have a := WaveFront.bundle (tendsto_pi_nhds.mp w)
  rw [build_zero] at a
  have t := b.add a
  rw [add_zero] at t
  filter_upwards [t.eventually h.near] with i e
  rw [←positive_iff,build_add]
  exact e

end Ricci5.Safety
