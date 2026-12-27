import Ricci5.KummerMomentFlowTrace
import Ricci5.KummerEchoActual
import Ricci5.KummerPondState

/-! # A common open-time period path for all the truncations -/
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

def axis (L : Setup) (l : ℝ) (X : Setup.Triple) (t u : ℝ) (s : Slot) : Spin :=
  fun i => L.field l X i s (L.b+t,u)

def raw (L : Setup) (l : ℝ) (X : Setup.Triple) : BaseMetric.Path :=
  fun t y => axis L l X t (y : ℂ).arg .v

omit [FlatShape] in
theorem axis_limit (k : Tendsto Z d (𝓝 X)) (L : Setup) (l t u : ℝ) (s : Slot) :
    Tendsto (fun i => axis L l (Z i) t u s) d (𝓝 (axis L l X t u s)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  exact tendsto_const_nhds.add (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp k i) s) (L.b+t,u))

theorem path (m : t ∈ Icc 0 a.T) : raw L a.l a.H t = a.path t := by
  unfold Panel.Stage.path AxialFamily.family
  rw [AxialFamily.stamp_on _ m]
  rfl

theorem selected (q : Pond.Prepared L l) (h : X ∈ L.ball l) (k : t < duration L) :
    ∃ a : Stage L, a.l = l ∧ a.H = X ∧ t < a.T := by
  obtain ⟨T,b,e⟩ := (q.and (Ioo_mem_nhdsLT k)).exists
  obtain ⟨a,x,y,z⟩ := b X h
  exact ⟨a,x,z,y.symm ▸ e.1⟩

theorem band (q : Pond.Prepared L l) (h : X ∈ L.ball l) (m : t ∈ Ico 0 (duration L))
    (y : Circle) : Mark.Band (raw L l X t y) ∧ Mark.scale (raw L l X t y) ≤ 1/144 := by
  obtain ⟨a,e,b,w⟩ := selected q h m.2
  rw [←e,←b,path (a:=a) ⟨m.1,w.le⟩]
  exact ⟨a.valid.ready.band _ _,a.valid.ready.small _ _⟩

theorem along (q : Pond.Prepared L l) (h : X ∈ L.ball l) (m : t ∈ Ico 0 (duration L))
    (k : Tendsto Z p (𝓝 X)) (e : ∀ᶠ i in p, Z i ∈ L.ball l) (y : Circle) :
    Along p (fun i => raw L l (Z i) t y) (raw L l X t y) :=
  ⟨axis_limit k _ _ _ _ _,(band q h m y).1,(band q h m y).2,e.mono fun _ r => band q r m y⟩

end Ricci5.MomentFlow
