import Ricci5.KummerSpatialPull

/-! # The transverse equations in fixed radial coordinates at every positive scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

open ALE (fromEuler toEuler eulerJac Spin)
variable {b r : ℝ} {v w : Spin}

variable {I : Type*} [Fintype I] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {g h r s : Jet X} {d q : Sharp X} {c : Change X}

structure Model (f : Frame X I) (g : Jet X) (d : Sharp X) (s : Jet X) : Prop where
  metric : g.Metric d
  flat : ∀ y z, ricci f g d y z = 0
  trace : f.trace d s.val = 0
  div : ∀ z, ∑ i, grad (christ d g.d) s (d (f.l i)) (f.e i) z = 0
  lich : ∀ y z, Kummer.Residual.lich f g d s y z = 0

theorem push_model {f : Frame X I} (p : Model f h q s) (e : c.Pulls g h) (m : g.Metric d)
    (t : c.Pulls r s) : Model f g d r := by
  refine ⟨m,?_,(pull_trace e m p.metric t f).symm.trans p.trace,?_,?_⟩
  · intro y z
    obtain ⟨y,rfl⟩ := c.J.surjective y
    obtain ⟨z,rfl⟩ := c.J.surjective z
    exact (e.ricci m p.metric f y z).symm.trans (p.flat _ _)
  · intro z
    obtain ⟨z,rfl⟩ := c.J.surjective z
    exact (pull_div e m p.metric t f z).symm.trans (p.div z)
  · intro y z
    obtain ⟨y,rfl⟩ := c.J.surjective y
    obtain ⟨z,rfl⟩ := c.J.surjective z
    exact (pull_lich e m p.metric t f y z).symm.trans (p.lich _ _)

theorem euler_model (ha : 0 < a) (hx : x ∈ chart a) (f : Frame Space4 I) (v : Spin) :
    Model f (spatial (G a) x) (B a x) (spatial (mode a v) x) :=
  ⟨(regular_EH ha hx).metric,flat ha hx f,trace_mode ha hx f v,div_mode ha hx f v,
    lich_mode ha hx f v⟩

theorem radial_model (hb : 0 < b) (hx : x ∈ chart 0) (f : Frame Space4 I) (v : Spin) :
    Model f (spatial (raw b) x) (raiseRaw b x) (spatial (rawMode b v) x) := by
  obtain ⟨a,ha,rfl⟩ : ∃ a, 0 < a ∧ a ^ 2 = b :=
    ⟨Real.sqrt b,Real.sqrt_pos.mpr hb,Real.sq_sqrt hb.le⟩
  have q := ALE.to_mem ha hx
  have w := push_model (euler_model ha q f v) (pull_raw ha q)
    (regular_raw (sq_pos_of_pos ha) (ALE.from_mem ha q)).metric (pull_mode ha q v)
  rw [ALE.from_to a hx] at w
  exact w

end Ricci5.Spatial
