import Ricci5.KummerWaveFrontLinear

/-! # Continuity of the three spatial layers of a tensor at a fixed site -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.WaveFront

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} {j : J}

variable (h : ∀ j, JetLimit d T (fun i => D i j) (R j) z)
    (m : z ∈ slab T) (g : ∀ j, Smooth T (R j) z) (k : ∀ᶠ i in d, ∀ j, Smooth T (D i j) z)
include h m

theorem values : Tendsto (fun i => (layer (D i) z).val) d (𝓝 (layer R z).val) := by
  simp only [layer_base]
  exact bundle fun j => at_point m (h j).value

theorem clock : Tendsto (fun i => timeRate T (D i) z) d (𝓝 (timeRate T R z)) :=
  tendsto_pi_nhds.mpr fun j => at_point m (h j).clock

include g k

theorem first : Tendsto (fun i => (layer (D i) z).d) d (𝓝 (layer R z).d) := by
  apply linear (Spatial.standard 5)
  intro b
  change Tendsto (fun n => (layer (D n) z).d (unit b)) _ (𝓝 ((layer R z).d (unit b)))
  rw [layer_d g]
  exact (bundle (u:=fun i j => ds b (D i j) z)
    (fun j => at_point m ((h j).spatial b))).congr' (k.mono fun _ l => (layer_d l b).symm)

theorem second : Tendsto (fun i => (layer (D i) z).dd) d (𝓝 (layer R z).dd) := by
  apply linear (Spatial.standard 5)
  intro b
  apply linear (Spatial.standard 5)
  intro e
  change Tendsto (fun n => (layer (D n) z).dd (unit b) (unit e)) _
    (𝓝 ((layer R z).dd (unit b) (unit e)))
  rw [layer_dd g]
  exact (bundle (u:=fun i j => ds b (ds e (D i j)) z)
    (fun j => at_point m ((h j).second b e))).congr' (k.mono fun _ l => (layer_dd l b e).symm)

theorem jet : Tendsto (fun i => layer (D i) z) d (𝓝 (layer R z)) :=
  (values h m).prodMk_nhds ((first h m g k).prodMk_nhds (second h m g k))

end Ricci5.WaveFront
