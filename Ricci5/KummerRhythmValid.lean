import Ricci5.KummerRhythmSource

/-! # Simultaneous validity of the actual source on all shorter strips -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rhythm

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration)
open Panel (Stage)
open Pencil (Stroke)
open MomentFlow (axis raw)
open Kummer.Terminal (Slot)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t r u c M l : ℝ} {s : Slot} {L : Setup}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
variable [FlatShape] {U V : Tensor} {B : ℝ} {P : FiveManifold} {A : Site}
    {a : Stage L} {j : Cascade.Universe L c l M}

theorem on_chart (q : Convey.Expanded c a U M) (s : Positive a U)
    (b : z.2 ∈ BaseMetric.domain patch A) (m : z ∈ slab a.T) :
    Canvas.Ready a.T (Canvas.plate patch A.index)
      (Canvas.current (path L a.l a.H) z) (A.take U) z := by
  rw [current_at m]
  have h := Ward.regular q
  refine ⟨Canvas.plate_sound ?_ fits.pos _ _,?_,s A z b m⟩
  · rw [actual m]
    exact a.valid.ready.band _ _
  exact fun j => (h A z b.1 m j).smooth.self_of_nhdsWithin m

theorem on_site (q : Convey.Expanded c a U M) (s : Positive a U)
    (m : t ∈ Icc 0 a.T) (P : FiveManifold) :
    Canvas.admissibleAt patch a.T (path L a.l a.H t P.2) U t P := by
  intro A h
  have k := on_chart q s (z:=(t,A.chart P)) (BaseMetric.domain_mem h) m
  have e : Circle.exp (BaseMetric.height (A.chart P)) = P.2 := by
    have b := congrArg Prod.snd (A.chart.left_inv h.1)
    rw [A.back] at b
    exact b
  unfold Canvas.current at k
  dsimp only at k
  rwa [e] at k

theorem valid (q : Pond.Prepared L l) (s : Safe L c l M) (h : X ∈ L.ball l)
    (k : U ∈ Pond.states L c l M) :
    Canvas.Valid patch (duration L) (path L l X) U := by
  refine ⟨Pond.symm k,fun g _ m => turn h m g,fun _ m y =>
    (MomentFlow.band q h m y).1,?_⟩
  intro t m
  obtain ⟨a,d,e,b⟩ := MomentFlow.selected q h m.2
  refine ⟨a.T,?_⟩
  rw [←d,←e]
  exact on_site (Pond.expanded k d) (s a d U k) ⟨m.1,b.le⟩

theorem local_source (q : Pond.Prepared L l) (s : Safe L c l M)
    (a : Stage L) (d : a.l = l) (h : X ∈ L.ball l) (k : U ∈ Pond.states L c l M) :
    Forcing a.T L.p.α (source L l X U) :=
  (valid q s h k).forcing fits L.p.holder a.cut.pos.le a.bound (mild h a.cut) (Ward.state k d)

end Ricci5.Rhythm
