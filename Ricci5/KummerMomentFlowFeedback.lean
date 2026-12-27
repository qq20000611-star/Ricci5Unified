import Ricci5.KummerMomentFlowRates

/-! # Passage to the limit in the full moving-cap reaction -/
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

def feedback (L : Setup) (l : ℝ) (X : Setup.Triple) (U : Tensor) (b : Tip)
    (t : ℝ) (y : Circle) : Spin :=
  let u := (y : ℂ).arg
  let v := raw L l X t y
  let j := axis L l X t u
  Recenter.drift v (speed v (j .t)) (speed v (j .z)) (curve v (j .z) (j .zz))
    (BoltFrame.material (field patch b U t u)) (BoltFrame.material (slope (field patch b U) t u))

theorem feedback_eq (m : t ∈ Icc 0 a.T) (U : Tensor) (b : Tip) (y : Circle) :
    feedback L a.l a.H U b t y = moment a.path a.T patch U b t y := by
  obtain ⟨h,k,w⟩ := rates m (y : ℂ).arg
  rw [Circle.exp_arg] at h k w
  unfold feedback moment atLift
  dsimp only
  rw [path m,Circle.exp_arg]
  change Recenter.drift _ (speed _ (Echo.phaseJet a t (y : ℂ).arg .t))
    (speed _ (Echo.phaseJet a t (y : ℂ).arg .z))
    (curve _ (Echo.phaseJet a t (y : ℂ).arg .z) (Echo.phaseJet a t (y : ℂ).arg .zz)) _ _ = _
  rw [h,k,w]
  rfl

theorem feedback_limit (q : Pond.Prepared L l) (h : X ∈ L.ball l) (m : t ∈ Ico 0 (duration L))
    (k : Tendsto Z p (𝓝 X)) (e : ∀ᶠ i in p, Z i ∈ L.ball l) (z : Traces p T v U)
    (r : t ∈ Icc 0 T) (b : Tip) (y : Circle) :
    Tendsto (fun i => feedback L l (Z i) (v i) b t y) p (𝓝 (feedback L l X U b t y)) := by
  have f := along q h m k e y
  have g := axis_limit k L l t (y : ℂ).arg
  exact (z.value r fits b (y : ℂ).arg).drift (z.derivative r fits b (y : ℂ).arg) f
    (f.speed_limit (g .t)) (f.speed_limit (g .z)) (f.curve_limit (g .z) (g .zz))

end Ricci5.MomentFlow
