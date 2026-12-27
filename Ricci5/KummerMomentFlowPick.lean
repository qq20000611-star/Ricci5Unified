import Ricci5.KummerMomentFlowFeedback

/-! # Joint continuity test for general inhomogeneities -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MomentFlow

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open CapRead Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
variable [FlatShape] {L : Setup} {c M l T t r S : ℝ} {a : Panel.Stage L} {z : Y}
    {P : FiveManifold} {x : E} {j : J} {U F : Tensor} {b : Tip}
    {I : Type*} {p : Ultrafilter I} {d : Filter I} {v : I → Tensor}
    {X : Setup.Triple} {Z : I → Setup.Triple} {y : Circle} {u : ℝ}
open Kummer.Terminal
open Kummer.PeriodFrame (magnitude)
open Panel (Stage)
open Outside (duration)

theorem eligible (a : Stage L) (h : Forcing a.T L.p.α F) (m : t ∈ Icc 0 a.T)
    (b : Tip) (u : ℝ) : Transverse.Eligible (field patch b F t u) := by
  have q : CapRead.Source a.T patch L.p.α a.path F :=
    ⟨a.valid.ready.toThin,fits,a.cut.pos,L.p.holder,h⟩
  exact (model fits a.T b F).eligible (q.estimates.cont L.p.holder ()) le_rfl m
    (overlap fits b F t u)

theorem pick_limit (q : Pond.Prepared L l) (h : X ∈ L.ball l) (m : t ∈ Icc 0 a.T)
    (k : Tendsto Z p (𝓝 X)) (e : ∀ᶠ i in p, Z i ∈ L.ball l)
    (z : Follows p t (fun i => views (v i)) (views F))
    (f : Forcing a.T L.p.α F) (g : ∀ᶠ i in p, Forcing a.T L.p.α (v i)) (b : Tip) (y : Circle) :
    Tendsto (fun i => TestZone.read patch (raw L l (Z i)) (v i) b t y) p
      (𝓝 (TestZone.read patch (raw L l X) F b t y)) := by
  have w := body z (eligible a f m b (y : ℂ).arg)
    (g.mono fun _ u => eligible a u m b (y : ℂ).arg) fits m
  exact w.pick (along q h (Pond.inside m) k e y)

end Ricci5.MomentFlow
