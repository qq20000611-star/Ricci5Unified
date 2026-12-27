import Ricci5.KummerRhythmValid

/-! # The actual nonlinear source meets the qualitative hypotheses of the simultaneous solver -/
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

open Cascade (Universe phase state ball)

theorem follows (q : Pond.Prepared L l) (s : Safe L c l M)
    (m : t ∈ Ico 0 (duration L)) (j : Universe L c l M)
    (p : Ultrafilter (Universe L c l M)) (e : p.toFilter ≤ 𝓝 j) :
    MomentFlow.Follows p.toFilter t (fun i : Universe L c l M => CapRead.views (residual i)) (CapRead.views (residual j)) := by
  have h (i : Universe L c l M) := valid q s (ball le_rfl i) i.property.1
  obtain ⟨a,g,_,w⟩ := MomentFlow.selected q (ball le_rfl j) m.2
  have r : Ward.Available p.toFilter a c M (state : Universe L c l M → Tensor) :=
    Eventually.of_forall fun i => Pond.expanded i.property.1 g
  have u := (Cascade.state_cont.tendsto j).mono_left e
  have b := (Cascade.phase_cont.tendsto j).mono_left e
  have y : t ∈ Icc 0 a.T := ⟨m.1,w.le⟩
  exact Canvas.Valid.follows (d:=p.toFilter) (F:=fun i => path L l (phase i)) (v:=state)
    fits m y (h j) h (Ward.state j.property.1 g)
    (fun i => Ward.state i.property.1 g) (current_limit m b (ball le_rfl j)
      (Eventually.of_forall fun i => ball le_rfl i))
    (fun A x l j => r.limit (p:=p) u (z:=(t,x)) y l j)

theorem data (q : Pond.Prepared L l) (s : Safe L c l M) :
    Cascade.Source L c l M L.width residual :=
  ⟨fun j => (valid q s (ball le_rfl j) j.property.1).symmetric fits,
    fun j a g => local_source q s a g (ball le_rfl j) j.property.1,
    fun _ m => follows q s m⟩

theorem formula (q : Pond.Prepared L l) (s : Safe L c l M)
    (h : X ∈ L.ball l) (k : U ∈ Pond.states L c l M)
    (m : t ∈ Ico 0 (duration L)) (d : x ∈ BaseMetric.domain patch A) :
    live (A.take (source L l X U)) (t,x) =
      Canvas.output (Canvas.plate patch A.index) (line L l X t (BaseMetric.height x))
        (A.take U) (t,x) := by
  unfold source
  rw [(valid q s h k).live_at fits (z:=(t,x)) d m,Canvas.current,read h m]

end Ricci5.Rhythm
