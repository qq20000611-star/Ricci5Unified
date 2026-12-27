import Ricci5.KummerCanvasImport
import Ricci5.KummerWaveFrontLayer

/-! # Simultaneous convergence of all tensor slots at variable spatial points -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} 
    {V W : J → Field} {z : Y} {a : E} {j : J}
open Cylinder Upgrade WaveFront
open Spatial (unit)
variable {I : Type*} {d : Filter I} {D : I → J → Field}
    {R : J → Field}

variable (h : ∀ j, JetLimit d T (fun i => D i j) (R j) z)
    (g : ∀ j, Smooth T (R j) z) (k : ∀ᶠ i : I × Y in joint d T z, ∀ j, Smooth T (D i.1 j) i.2)
include h

theorem values : Tendsto (fun i : I × Y => (layer (D i.1) i.2).val) (joint d T z) (𝓝 (layer R z).val) := by
  simp only [layer_base]
  exact bundle (u:=fun (i : I × Y) j => D i.1 j i.2) fun j => (h j).value

include g k

theorem first : Tendsto (fun i : I × Y => (layer (D i.1) i.2).d) (joint d T z) (𝓝 (layer R z).d) := by
  apply linear (Spatial.standard 5)
  intro b
  change Tendsto (fun n : I × Y => (layer (D n.1) n.2).d (unit b)) _ (𝓝 ((layer R z).d (unit b)))
  rw [layer_d g]
  exact (bundle (u:=fun (i : I × Y) j => ds b (D i.1 j) i.2)
    (fun j => ((h j).spatial b))).congr' (k.mono fun _ l => (layer_d l b).symm)

theorem second : Tendsto (fun i : I × Y => (layer (D i.1) i.2).dd) (joint d T z) (𝓝 (layer R z).dd) := by
  apply linear (Spatial.standard 5)
  intro b
  apply linear (Spatial.standard 5)
  intro e
  change Tendsto (fun n : I × Y => (layer (D n.1) n.2).dd (unit b) (unit e)) _
    (𝓝 ((layer R z).dd (unit b) (unit e)))
  rw [layer_dd g]
  exact (bundle (u:=fun (i : I × Y) j => ds b (ds e (D i.1 j)) i.2)
    (fun j => ((h j).second b e))).congr' (k.mono fun _ l => (layer_dd l b e).symm)

theorem jet : Tendsto (fun i : I × Y => layer (D i.1) i.2) (joint d T z) (𝓝 (layer R z)) :=
  (values h).prodMk_nhds ((first h g k).prodMk_nhds (second h g k))

end Ricci5.Canvas
