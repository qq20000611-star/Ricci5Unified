import Ricci5.CapAncientCore
import Ricci5.EguchiHansonTensorObservation
import Ricci5.CapFiniteComparison
import Ricci5.FlatHeatLiouville

/-! Cases for marked values of blow-up limits. Time is translated so
that the observation occurs at time zero. For a flat lift it suffices to
follow a single component, and on the complete core one follows its norm. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
namespace Ricci5.Kummer.CapHeat
open FlatHeat Hopf FlatCone Ricci5.CapMoments

open Ricci5.EguchiHanson.Link (TensorObservation OpenChart Angle strip)
open Ricci5.PeriodMoments.QuaternionFrame (Columns)

inductive ModelValue : ℝ → Prop
  | conePast (u : Field) {c d C : ℝ} (hc : 0≤c) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
      (sol : ∀ s≤0, ∀ B : ℝ, 0<B → Solution u c s 0 B)
      (growth : ∀ t≤0, ∀ z : ℝ, ∀ x : Source, 0<mass x → |u (t,z,x)|≤C*mass x^d)
      (z : ℝ) (x : Source) (hx : 0<mass x) : ModelValue |u (0,z,x)|
  | coneInitial (u : Field) {c s d C : ℝ} (hc : 0≤c) (ht : s≤0)
      (hd : -1<d) (hd' : d<0) (hC : 0≤C)
      (sol : ∀ B : ℝ, 0<B → Solution u c s 0 B)
      (growth : ∀ t∈Icc s 0, ∀ z : ℝ, ∀ x : Source, 0<mass x → |u (t,z,x)|≤C*mass x^d)
      (initial : ∀ z : ℝ, ∀ x : Source, 0<mass x → u (s,z,x)=0)
      (z : ℝ) (x : Source) (hx : 0<mass x) : ModelValue |u (0,z,x)|
  | ballPast (u : Field) {c d C B : ℝ} (hc : 0≤c) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
      (sol : ∀ s≤0, Solution u c s 0 B)
      (growth : ∀ t≤0, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → |u (t,z,x)|≤C*mass x^d)
      (lateral : ∀ t≤0, ∀ z : ℝ, ∀ x : Source, mass x=B → u (t,z,x)=0)
      (z : ℝ) (x : Source) (hx : 0<mass x) (hb : mass x≤B) : ModelValue |u (0,z,x)|
  | ballInitial (u : Field) {c s d C B : ℝ} (hc : 0≤c) (ht : s≤0)
      (hd : -1<d) (hd' : d<0) (hC : 0≤C)
      (sol : Solution u c s 0 B)
      (growth : ∀ t∈Icc s 0, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → |u (t,z,x)|≤C*mass x^d)
      (initial : ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → u (s,z,x)=0)
      (lateral : ∀ t∈Icc s 0, ∀ z : ℝ, ∀ x : Source, mass x=B → u (t,z,x)=0)
      (z : ℝ) (x : Source) (hx : 0<mass x) (hb : mass x≤B) : ModelValue |u (0,z,x)|
  | coreInitial {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
      (u : Profile X E) {s c B : ℝ} (hc : 0≤c) (ht : s≤0) (hB : 0≤B)
      (sol : CoreSubsolution (fun t z x => ‖u t z x‖^2) s 0 c B)
      (z : ℝ) (x : X) : ModelValue ‖u 0 z x‖
  | tensorPast {μ : Measure OpenChart} [μ.IsOpenPosMeasure] {a c z : ℝ}
      {u : Profile OpenChart Columns} (ha : 0<a) (hc : 0<c)
      (obs : TensorObservation μ a c u z) (x : ℝ × Angle) (hx : x∈strip) : ModelValue (obs.value x)
  | corePast {X E : Type} [TopologicalSpace X] [MeasurableSpace X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {μ : Measure X} [μ.IsOpenPosMeasure] (u : Profile X E) {c : ℝ} (hc : 0<c)
      (p : AncientDerivatives μ c 0 u) (A : StationaryModes X E)
      (bound : ∀ x, ∃ M, ∀ t≤0, ∀ z, ‖u t z x‖≤M)
      (z : ℝ) (con : Continuous (u 0 z)) (ad : A.admissible (u 0 z))
      (eqn : ∀ x, p.ut 0 z x=c • p.uzz 0 z x + A.act (u 0 z) x)
      (limits : ∀ i, MaterialLimit μ (A.Z i) (u 0 z)) (x : X) : ModelValue ‖u 0 z x‖

theorem ModelValue.zero {r : ℝ} (h : ModelValue r) : r=0 := by
  cases h with
  | conePast u hc hd hd' hC sol growth z x hx =>
    rw [ancient_cone_zero hc hd hd' hC sol growth z hx,abs_zero]
  | coneInitial u hc ht hd hd' hC sol growth initial z x hx =>
    rw [finite_cone_zero hc ht hd hd' hC sol growth initial z hx,abs_zero]
  | ballPast u hc hd hd' hC sol growth lateral z x hx hb =>
    rw [ancient_ball_zero hc hd hd' hC sol growth lateral z hx hb,abs_zero]
  | ballInitial u hc ht hd hd' hC sol growth initial lateral z x hx hb =>
    rw [finite_ball_zero hc ht hd hd' hC sol growth initial lateral z hx hb,abs_zero]
  | coreInitial u hc ht hB sol z x =>
    have b : ‖u 0 z x‖^2≤0 := finite_core_maximum hc ht hB sol z x
    exact le_antisymm (by nlinarith) (norm_nonneg _)
  | tensorPast ha hc obs _ hx => exact obs.zero ha hc hx
  | corePast u hc p A bound z con ad eqn limits x =>
    rw [ancient_core_zero hc p A bound z con ad eqn limits,Pi.zero_apply,norm_zero]

end Ricci5.Kummer.CapHeat
