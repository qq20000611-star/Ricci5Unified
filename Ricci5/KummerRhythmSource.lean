import Ricci5.KummerRhythmLimits

/-! # Specialization to the phase and tensor state of the simultaneous fixed point -/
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

omit [FlatShape] in
theorem current_limit (m : t ∈ Ico 0 (duration L)) (k : Tendsto Z d (𝓝 X))
    (h : X ∈ L.ball l) (g : ∀ᶠ i in d, Z i ∈ L.ball l) (x : E) :
    Tendsto (fun w : I × E => Canvas.current (path L l (Z w.1)) (t,w.2))
      (d ×ˢ 𝓝 x) (𝓝 (Canvas.current (path L l X) (t,x))) := by
  have l := tendsto_fst (f:=d) (g:=𝓝 x)
  have a : Continuous BaseMetric.height := by unfold BaseMetric.height; fun_prop
  have r := curve_limit m (k.comp l) (l.eventually g) ((a.tendsto x).comp (tendsto_snd (f:=d)))
  unfold Canvas.current
  rw [read h m]
  exact r.congr' ((l.eventually g).mono fun y b => (read b m _).symm)

def source (L : Setup) (l : ℝ) (X : Setup.Triple) (U : Tensor) : Tensor :=
  Canvas.supply fits (duration L) (path L l X) U

def residual (j : Cascade.Universe L c l M) :=
  source L l (Cascade.phase j) (Cascade.state j)

def Positive (a : Stage L) (U : Tensor) :=
  ∀ (A : Site) (z : Y), z.2 ∈ BaseMetric.domain patch A → z ∈ slab a.T →
    Canvas.definite (Canvas.plate patch A.index) (line L a.l a.H z.1 (BaseMetric.height z.2))
      (A.take U) z

def Safe (L : Setup) (c l M : ℝ) : Prop :=
  ∀ (a : Stage L), a.l = l → ∀ U ∈ Pond.states L c l M, Positive a U

theorem current_at (m : z ∈ slab a.T) :
    Canvas.current (path L a.l a.H) z = line L a.l a.H z.1 (BaseMetric.height z.2) :=
  read a.phase (Canvas.smaller a.bound m) _

theorem actual (m : z ∈ slab a.T) :
    (line L a.l a.H z.1 (BaseMetric.height z.2)).value =
      BaseMetric.period a.path z := by
  rw [←current_at m,Canvas.current,value,MomentFlow.path m]
  rfl

end Ricci5.Rhythm
