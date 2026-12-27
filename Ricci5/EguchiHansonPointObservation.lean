import Ricci5.EguchiHansonDerivedAncient
import Ricci5.EguchiHansonPhysicalObservation

/-! One marked time and point of the axis suffice. Only the original
undifferentiated heat equation and two decay bounds are required in
addition to the regularity, boundedness and physical moment hypotheses. -/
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

variable {σ C z : ℝ} {u : PointHeat ha c 0}
  {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

def PointHeat.Estimates.observation (p : u.Estimates σ C) (hc : 0<c) (b : u.Bounded)
    (rep : u.val 0 z=assemble Q) (cp : ∀ i, CompactPair a (Q i) (U i) (B i))
    (mom : ∀ j, MaterialLimit (chartVol ha) (modeField a j) (u.val 0 z))
    {value : ℝ × Angle → ℝ} (cont : ContinuousOn value strip)
    (agrees : ∀ x : OpenChart, value x.val=‖u.val 0 z x‖) :
    PowerObservation ha c u.val z where
  heat := p.derived hc b
  bound := b
  con := u.con 0 le_rfl z
  Q := Q
  U := U
  B := B
  rep := rep
  compactified := cp
  slice := p.derivedSlice hc b z
  moments := mom
  value := value
  continuous := cont
  agrees := agrees

theorem PointHeat.Estimates.zero (p : u.Estimates σ C) (hc : 0<c) (b : u.Bounded)
    (rep : u.val 0 z=assemble Q) (cp : ∀ i, CompactPair a (Q i) (U i) (B i))
    (mom : ∀ j, MaterialLimit (chartVol ha) (modeField a j) (u.val 0 z)) :
    ∀ t≤0, ∀ y, u.val t y=0 := by
  have r := (chart_normal ha rep (u.slice 0 le_rfl z).normal).regularity ha cp
  have s (x : EulerShell) (m : x∈regularBox a) :
      tensorLichnerowicz a (chartTensor a Q) (coords x)=0 := by
    rw [lich_germ a (chart_agrees ha rep m)]
    exact p.stationary hc b le_rfl z x m
  have test := fun i => (r.split ha cp s i).tested ha (cp i) i
  intro t ht y
  rw [p.constant_value hc b ht y z]
  apply material_kernel_zero (u.con 0 le_rfl z) _ mom
  exact ⟨fun i => coefficient a (B i),fun x =>
    (congrFun rep x).trans ((tested_classification ha test).1 x)⟩

variable {h1 : (0:ℝ)<1} {v : PointHeat h1 c 0} {tests : PhysicalTests h1}

/-- The entire ancient trace-free field vanishes. The marked norm, including
the bolt, is a valid observation for the moving-cap compactness argument. -/
theorem PhysicalLimit.point_rigidity (m : PhysicalLimit tests (v.val 0 z))
    (hc : 0<c) (p : v.Estimates σ C) (b : v.Bounded)
    (rep : v.val 0 z=assemble Q) (cp : ∀ i, CompactPair 1 (Q i) (U i) (B i))
    {value : ℝ × Angle → ℝ} (cont : ContinuousOn value strip)
    (agrees : ∀ x : OpenChart, value x.val=‖v.val 0 z x‖) :
    (∀ t≤0, ∀ y, v.val t y=0) ∧ ∀ x∈strip, ModelValue (value x) :=
  ⟨p.zero hc b rep cp m.material,
    fun _ hx => (p.observation hc b rep cp m.material cont agrees).model hc hx⟩


end Ricci5.EguchiHanson.Link
