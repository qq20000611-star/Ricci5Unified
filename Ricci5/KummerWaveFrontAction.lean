import Ricci5.KummerWaveFrontDiffusion
import Ricci5.KummerWaveFrontFace

/-! # Continuity of the open-strip equation before the cap correction -/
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

theorem at_site (g : Ward.Available p a c M v) (h : Tendsto v p (𝓝 U))
    (k : z.2 ∈ A.chart.target) (m : z ∈ slab a.T) :
    Tendsto (fun i => layer (A.take (v i)) z) p (𝓝 (layer (A.take U) z)) :=
  jet (D:=fun i => A.take (v i)) (g.limit h m k) m
    (fun j => (g.regular h A z k m j).smooth.self_of_nhdsWithin m)
    (g.mono fun _ e j => (Ward.regular e A z k m j).smooth.self_of_nhdsWithin m)

theorem action_limit (g : Ward.Available p a c M v) (h : Tendsto v p (𝓝 U))
    (k : x ∈ A.chart.target) (m : t ∈ Ioo 0 a.T) (e : Along p W w) :
    Tendsto (fun i => ProductAtlas.action (Frozen.model fits (W i)) (v i) A (duration L) t x)
      p (𝓝 (ProductAtlas.action (Frozen.model fits w) U A (duration L) t x)) := by
  have q : (t,x) ∈ slab a.T := Ioo_subset_Icc_self m
  have d : t ∈ Ioo 0 (duration L) := ⟨m.1,m.2.trans a.bound⟩
  have r := clock (D:=fun i => A.take (v i)) (R:=A.take U) (g.limit h q k) q
  have s := at_site (A:=A) g h k q
  have l := diffuse (background (A:=A) (z:=(t,x)) e k) (inverse (A:=A) (z:=(t,x)) e k) s
  simp only [same_action d m]
  exact r.sub l

end Ricci5.WaveFront
