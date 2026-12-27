import Ricci5.KummerWaveFrontLayer

/-! # Joint continuity of the full frozen spatial action at an arbitrary site -/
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
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

theorem positive (h : Mark.Band w) (k : x ∈ A.chart.target) :
    (ProductAtlas.sq (Frozen.table fits A (w,x))).PosDef :=
  BaseMetric.definite_iff.mp (BaseMetric.frozen_pos fits h (A.chart.map_target k))

theorem background (h : Along p W w) (m : z.2 ∈ A.chart.target) :
    Tendsto (fun i => layer (A.take (Frozen.model fits (W i))) z) p
      (𝓝 (layer (A.take (Frozen.model fits w)) z)) := by
  have g := (Frozen.jet_smooth fits h.good m).continuousAt.tendsto.comp
    (h.conv.prodMk_nhds (tendsto_const_nhds (x:=z.2)))
  exact g

theorem inverse (h : Along p W w) (m : z.2 ∈ A.chart.target) :
    Tendsto (fun i => raise (A.take (Frozen.model fits (W i))) z) p
      (𝓝 (raise (A.take (Frozen.model fits w)) z)) := by
  have g := (Horizon.inv_smooth (Frozen.joint fits h.good m)
    (positive h.good m)).continuousAt.tendsto.comp
      (h.conv.prodMk_nhds (tendsto_const_nhds (x:=z.2)))
  have eq (w : Spin) (k : Mark.Band w) :
      (build (Frozen.table fits A (w,z.2))).inverse =
        raise (A.take (Frozen.model fits w)) z := (Spatial.dual (positive k m)).inverse
  rw [eq w h.good] at g
  exact g.congr' (h.near.mono fun i a => eq _ a.1)

omit [FlatShape] in
theorem diffuse {g r : Jet Space5} {b : Sharp Space5}
    {G R : I → Jet Space5} {B : I → Sharp Space5}
    (a : Tendsto G d (𝓝 g)) (e : Tendsto B d (𝓝 b)) (c : Tendsto R d (𝓝 r)) :
    Tendsto (fun i => diffused (G i) (B i) (R i)) d (𝓝 (diffused g b r)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  let f (u : Jet Space5 × Sharp Space5 × Jet Space5) :=
    Kummer.Residual.lich (Spatial.standard 5) u.1 u.2.1 u.2.2 (unit j.val.1) (unit j.val.2)
  have q : ContDiff ℝ 1 f := by unfold f; fun_prop
  have l (g : Jet Space5) (b : Sharp Space5) (r : Jet Space5) :
      diffused g b r j = f (g,b,r) := rfl
  simp only [l]
  have u := (q.continuous.tendsto _).comp (a.prodMk_nhds (e.prodMk_nhds c))
  exact u

end Ricci5.WaveFront
