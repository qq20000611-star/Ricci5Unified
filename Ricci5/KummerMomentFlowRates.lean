import Ricci5.KummerMomentFlowPath

/-! # Algebraic area velocities valid at both time faces -/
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

def speed (v w : Spin) := Echo.dot v w / magnitude v
def curve (v w u : Spin) :=
  (Echo.dot w w + Echo.dot v u - (speed v w)^2) / magnitude v

omit [FlatShape] in
theorem dot_limit {V W : I → Spin} {v w : Spin}
    (k : Tendsto V d (𝓝 v)) (m : Tendsto W d (𝓝 w)) :
    Tendsto (fun i => Echo.dot (V i) (W i)) d (𝓝 (Echo.dot v w)) := by
  have e (i) := (tendsto_pi_nhds.mp k i).mul (tendsto_pi_nhds.mp m i)
  exact ((e 0).add (e 1)).add (e 2)

variable {V W B : I → Spin} {v₀ w u₀ : Spin}

omit [FlatShape] in
theorem Along.speed_limit (k : Along p V v₀) (m : Tendsto W p (𝓝 w)) :
    Tendsto (fun i => speed (V i) (W i)) p (𝓝 (speed v₀ w)) :=
  (dot_limit k.conv m).div k.area (ALE.regular.positive k.good.1).ne'

omit [FlatShape] in
theorem Along.curve_limit (k : Along p V v₀) (m : Tendsto W p (𝓝 w))
    (h : Tendsto B p (𝓝 u₀)) :
    Tendsto (fun i => curve (V i) (W i) (B i)) p (𝓝 (curve v₀ w u₀)) :=
  (((dot_limit m m).add (dot_limit k.conv h)).sub ((k.speed_limit m).pow 2)).div
    k.area (ALE.regular.positive k.good.1).ne'

theorem rates (m : t ∈ Icc 0 a.T) (u : ℝ) :
    speed (a.path t (Circle.exp u)) (Echo.phaseJet a t u .t) = Echo.bt a t u ∧
    speed (a.path t (Circle.exp u)) (Echo.phaseJet a t u .z) = Echo.bz a t u ∧
    curve (a.path t (Circle.exp u)) (Echo.phaseJet a t u .z) (Echo.phaseJet a t u .zz) =
      Echo.bzz a t u := by
  have k : CapRead.area a.path t u ≠ 0 := (ALE.regular.positive (a.valid.ready.band t (Circle.exp u)).1).ne'
  have hz : speed (a.path t (Circle.exp u)) (Echo.phaseJet a t u .z) = Echo.bz a t u :=
    (div_eq_iff k).mpr ((Echo.space m u).1.symm.trans (mul_comm _ _))
  refine ⟨(div_eq_iff k).mpr ((Echo.time m u).symm.trans (mul_comm _ _)),hz,?_⟩
  unfold curve
  rw [hz]
  exact (div_eq_iff k).mpr ((Echo.space m u).2.symm.trans (mul_comm _ _))

end Ricci5.MomentFlow
