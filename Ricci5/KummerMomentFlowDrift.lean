import Ricci5.KummerMomentFlowRead

/-! # Continuity of the normalized projection and the differentiated moment constraint -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MomentFlow

open MeasureTheory Metric
open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame Transverse
open ALE (rad Spin)
open EguchiHanson.AngularForms
open Kummer.PeriodFrame (magnitude)

variable {I : Type*} {l : Filter I} {p : Ultrafilter I} {b : ℝ} {β : I → ℝ}
    {H W : I → Sections} {A B : Sections} {v : Spin} {V : I → Spin}
    {q : EulerShell} {d : Bool} {x : Space4} {X : I → Space4}

variable [FlatShape]

structure Along (p : Ultrafilter I) (V : I → Spin) (v : Spin) : Prop where
  conv : Tendsto V p (𝓝 v)
  good : Mark.Band v
  small : Mark.scale v ≤ 1/144
  near : ∀ᶠ i in p, Mark.Band (V i) ∧ Mark.scale (V i) ≤ 1/144

structure Family (p : Ultrafilter I) (H : I → Sections) (A : Sections) : Prop where
  joint : Varies p H A
  good : Eligible A
  near : ∀ᶠ i in p, Eligible (H i)

omit [FlatShape] in
theorem Along.area (m : Along p V v) :
    Tendsto (fun i => magnitude (V i)) p (𝓝 (magnitude v)) :=
  (ALE.regular.area m.good.1).continuousAt.tendsto.comp m.conv

theorem Family.read (f : Family p H A) (m : Along p V v) (J : Kernel) :
    Tendsto (fun i => J.read (magnitude (V i)) (material (H i))) p
      (𝓝 (J.read (magnitude v) (material A))) :=
  f.joint.read f.good m.good.pos m.small m.area (by
    filter_upwards [f.near,m.near] with i a b using ⟨a,b.1.pos,b.2⟩) J

theorem Family.pick (f : Family p H A) (m : Along p V v) :
    Tendsto (fun i => Recenter.pick (V i) (material (H i))) p
      (𝓝 (Recenter.pick v (material A))) :=
  rotate m.good m.conv (tendsto_pi_nhds.mpr fun i =>
    f.read m (profile (VolumeRead.Profile.first (ALE.testAxis i))))

theorem Family.drift (f : Family p H A) (g : Family p W B) (m : Along p V v)
    {t z s : I → ℝ} {t₀ z₀ s₀ : ℝ}
    (u : Tendsto t p (𝓝 t₀)) (l : Tendsto z p (𝓝 z₀)) (w : Tendsto s p (𝓝 s₀)) :
    Tendsto (fun i => Recenter.drift (V i) (t i) (z i) (s i) (material (H i)) (material (W i))) p
      (𝓝 (Recenter.drift v t₀ z₀ s₀ (material A) (material B))) := by
  rw [drift_eq m.good]
  have a := l.div m.area m.good.pos.ne'
  have h : Tendsto (fun i => rawSide (magnitude (V i)) (t i) (z i) (s i) (H i) (W i)) p
      (𝓝 (rawSide (magnitude v) t₀ z₀ s₀ A B)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    let R := VolumeRead.Profile.first (ALE.testAxis j)
    have q := u.div m.area m.good.pos.ne'
    have y := w.div m.area m.good.pos.ne'
    exact (((((q.sub y).add (a.pow 2)).mul (f.read m (profile R.step))).sub
      ((a.const_mul 2).mul (g.read m (profile R.step)))).sub
        ((a.pow 2).mul (f.read m (profile R.step.step)))).add (f.read m (leak (ALE.testAxis j)))
  apply (rotate m.good m.conv h).congr'
  filter_upwards [m.near] with i n using (drift_eq n.1).symm

end Ricci5.MomentFlow
