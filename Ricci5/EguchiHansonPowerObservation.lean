import Ricci5.EguchiHansonPowerAncient

/-! Pointwise ancient trace-free tensor rigidity in the actual metric
measure. Neither an abstract operator nor a Hilbert heat solution
appears among the data of this observation. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

open Ricci5.CapMoments
variable {z : ℝ} {v : Profile OpenChart Columns} {Q : Fin 3 → Coeff}

theorem chart_agrees (ha : 0<a) {f : OpenChart → Columns} (rep : f=assemble Q)
    {y : EulerShell} (m : y∈regularBox a) :
    chartTensor a Q=ᶠ[𝓝 (coords y)]sliceMatrix ha f := by
  have c : Continuous euler := by unfold euler; fun_prop
  have e : euler (coords y)∈regularBox a := m
  filter_upwards [c.continuousAt.eventually ((open_box a).mem_nhds e)] with u mu
  simp only [rep,chartTensor,inAdaptedFrame,sliceMatrix,assemble,toOpen_eq ha mu]
  rfl

def chart_normal (ha : 0<a) {f : OpenChart → Columns} (rep : f=assemble Q)
    (r : NormalTensor a (sliceMatrix ha f)) : NormalTensor a (chartTensor a Q) where
  tensor := { r.tensor with
    agrees := fun _ m => (chart_agrees ha rep m).eq_of_nhds.trans (r.tensor.agrees _ m) }
  covariant k := { r.covariant k with
    agrees := fun _ m => (frameNabla_germ a (chart_agrees ha rep m) k).trans
      ((r.covariant k).agrees _ m) }

structure PowerObservation (ha : 0<a) (c : ℝ) (v : Profile OpenChart Columns) (z : ℝ) where
  heat : PowerAncient ha c 0 v
  bound : ∀ x, ∃ M, ∀ t≤0, ∀ z, ‖v t z x‖≤M
  con : Continuous (v 0 z)
  Q : Fin 3 → Coeff
  U : Fin 3 → Family
  B : Fin 3 → Family
  rep : v 0 z=assemble Q
  compactified : ∀ i, CompactPair a (Q i) (U i) (B i)
  slice : HeatSlice ha c (v 0 z) (heat.t₁.W.W.val 0 z) (heat.z₂.W.W.val 0 z)
  moments : ∀ j, MaterialLimit (chartVol ha) (modeField a j) (v 0 z)
  value : ℝ × Angle → ℝ
  continuous : ContinuousOn value strip
  agrees : ∀ x : OpenChart, value x.val=‖v 0 z x‖

namespace PowerObservation

theorem equation (p : PowerObservation ha c v z) (hc : 0<c) :
    heatEquationAt a p.Q (c • p.heat.actual.uzz 0 z-p.heat.actual.ut 0 z) := by
  obtain ⟨t,u⟩ := p.heat.stationary hc p.bound z
  change heatEquationAt a p.Q (c • p.heat.z₂.W.W.val 0 z-p.heat.t₁.W.W.val 0 z)
  intro y m _
  have eq := p.slice.equation y m
  rw [lich_germ a (chart_agrees ha p.rep m),eq,t,u]
  have e : entries 0=0 := by ext i j; simp [entries]
  simp only [sliceMatrix,Pi.zero_apply,smul_zero,sub_zero,adaptedEntries,e,
    Matrix.mul_zero,Matrix.zero_mul,add_zero]

def observation (p : PowerObservation ha c v z) (hc : 0<c) :
    PointwiseObservation (chartVol ha) a c p.heat.extended z where
  derivs := p.heat.actual
  bound := p.heat.past_bound p.bound
  con := by rw [p.heat.extended_eq le_rfl]; exact p.con
  Q := p.Q
  U := p.U
  B := p.B
  rep := by rw [p.heat.extended_eq le_rfl]; exact p.rep
  regularity := (chart_normal ha p.rep p.slice.normal).regularity ha p.compactified
  compactified := p.compactified
  equation := p.equation hc
  moments := by rw [p.heat.extended_eq le_rfl]; exact p.moments
  value := p.value
  continuous := p.continuous
  agrees := by rw [p.heat.extended_eq le_rfl]; exact p.agrees

theorem model (p : PowerObservation ha c v z) (hc : 0<c) {x : ℝ × Angle}
    (m : x∈strip) : ModelValue (p.value x) :=
  (p.observation hc).model ha hc m

theorem zero (p : PowerObservation ha c v z) (hc : 0<c) {x : ℝ × Angle}
    (m : x∈strip) : p.value x=0 := (p.model hc m).zero

theorem vanishes (p : PowerObservation ha c v z) (hc : 0<c) : v 0 z=0 := by
  funext x
  exact norm_eq_zero.mp ((p.agrees x).symm.trans (p.zero hc (inside_strip x.property)))

end PowerObservation

end Ricci5.EguchiHanson.Link
