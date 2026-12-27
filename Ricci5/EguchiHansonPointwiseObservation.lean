import Ricci5.EguchiHansonTestedFromEquation
import Ricci5.CapBlowupLimits

/-! The pointwise tensor PDE at the marked time and axial location
supplies the old weak observation, including on the exceptional sphere. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms
variable {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

open Ricci5.PeriodMoments.QuaternionFrame Ricci5.Kummer.CapHeat Ricci5.CapMoments
variable {μ : Measure OpenChart} [μ.IsOpenPosMeasure] {c T z : ℝ}
  {v : Profile OpenChart Columns}

theorem tests_from_heat (ha : 0<a) (hc : 0<c)
    (p : AncientDerivatives μ c T v)
    (bound : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖v t z x‖≤M)
    (r : TensorRegularity a Q) (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    (eq : heatEquationAt a Q (c • p.uzz T z-p.ut T z)) :
    ∀ j, TestedPair a (c • p.uzz T z-p.ut T z) j (Q j) (U j) (B j) := by
  rw [p.axial_zero hc bound z,p.time_zero hc bound z,smul_zero,sub_zero] at eq ⊢
  exact heat_split ha r h eq

theorem pointwise_past_zero (ha : 0<a) (hc : 0<c)
    (p : AncientDerivatives μ c T v)
    (bound : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖v t z x‖≤M)
    (con : Continuous (v T z)) (rep : v T z=assemble Q)
    (r : TensorRegularity a Q) (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    (eq : heatEquationAt a Q (c • p.uzz T z-p.ut T z))
    (limits : ∀ i, MaterialLimit μ (modeField a i) (v T z)) : v T z=0 :=
  ancient_tensor_zero ha hc p bound z con rep (tests_from_heat ha hc p bound r h eq) limits

structure PointwiseObservation (μ : Measure OpenChart) [μ.IsOpenPosMeasure]
    (a c : ℝ) (v : Profile OpenChart Columns) (z : ℝ) where
  derivs : AncientDerivatives μ c 0 v
  bound : ∀ x, ∃ M, ∀ t≤0, ∀ z, ‖v t z x‖≤M
  con : Continuous (v 0 z)
  Q : Fin 3 → Coeff
  U : Fin 3 → Family
  B : Fin 3 → Family
  rep : v 0 z=assemble Q
  regularity : TensorRegularity a Q
  compactified : ∀ i, CompactPair a (Q i) (U i) (B i)
  equation : heatEquationAt a Q (c • derivs.uzz 0 z-derivs.ut 0 z)
  moments : ∀ j, MaterialLimit μ (modeField a j) (v 0 z)
  value : ℝ × Angle → ℝ
  continuous : ContinuousOn value strip
  agrees : ∀ x : OpenChart, value x.val=‖v 0 z x‖

def PointwiseObservation.toWeak (p : PointwiseObservation μ a c v z) (ha : 0<a) (hc : 0<c) :
    TensorObservation μ a c v z :=
  ⟨p.derivs,p.bound,p.con,p.Q,p.U,p.B,p.rep,
    tests_from_heat ha hc p.derivs p.bound p.regularity p.compactified p.equation,
    p.moments,p.value,p.continuous,p.agrees⟩

theorem PointwiseObservation.model (p : PointwiseObservation μ a c v z) (ha : 0<a) (hc : 0<c)
    (m : x∈strip) : ModelValue (p.value x) :=
  ModelValue.tensorPast ha hc (p.toWeak ha hc) x m

theorem PointwiseObservation.zero (p : PointwiseObservation μ a c v z) (ha : 0<a) (hc : 0<c)
    (m : x∈strip) : p.value x=0 := (p.model ha hc m).zero

end Ricci5.EguchiHanson.Link
