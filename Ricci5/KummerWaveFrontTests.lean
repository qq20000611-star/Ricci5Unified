import Ricci5.KummerWaveFrontAction

/-! # Limits of the two sides of the projected equation -/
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

open MomentFlow (along inject_limit pick_limit feedback_limit tracks)

variable (q : Prepared L l) (s : X ∈ L.ball l) (r : Tendsto Z p (𝓝 X))
    (u : ∀ᶠ i in p, Z i ∈ L.ball l)
include q s r u

theorem left_limit (g : Ward.Available p a c M v) (h : Tendsto v p (𝓝 U))
    (m : t ∈ Ioo 0 a.T) (k : P ∈ A.chart.source) :
    Tendsto (fun i => left L l (Z i) (v i) A t P) p (𝓝 (left L l X U A t P)) := by
  have f := Ioo_subset_Icc_self m
  have e := Pond.inside (a:=a) f
  have w := along q s e r u P.2
  have b := action_limit g h (A.chart.map_source k) m w
  have d := (A.pick P).symm.continuous_of_finiteDimensional.continuousAt.tendsto.comp b
  have j := feedback_limit q s e r u (tracks g h) f
  have n := inject_limit (D:=fun i b => - feedback L l (Z i) (v i) b t P.2)
    (R:=fun b => - feedback L l X U b t P.2) w (fun b => (j b P.2).neg) P
  exact d.sub n

theorem right_limit (m : t ∈ Icc 0 a.T)
    (z : MomentFlow.Follows p t (fun i => CapRead.views (v i)) (CapRead.views F))
    (f : Forcing a.T L.p.α F) (g : ∀ᶠ i in p, Forcing a.T L.p.α (v i))
    (h : Tendsto (fun i => v i (t,P)) p (𝓝 (F (t,P)))) :
    Tendsto (fun i => right L l (Z i) (v i) (t,P)) p (𝓝 (right L l X F (t,P))) := by
  have w := along q s (Pond.inside m) r u P.2
  have k := inject_limit
    (D:=fun i b => TestZone.read patch (raw L l (Z i)) (v i) b t P.2)
    (R:=fun b => TestZone.read patch (raw L l X) F b t P.2) w
    (fun b => pick_limit q s m r u z f g b P.2) P
  exact h.sub k

end Ricci5.WaveFront
