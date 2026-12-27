import Ricci5.KummerResponseLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local five-dimensional metrics and the matching time gauge for
arbitrary C³ two-variable area paths in a fixed parameter ball. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight
local notation "∞" => (⊤ : ℕ∞)
variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ m ρ C : ℝ}
    {hm : 0 < m} {L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ}
    {u : Tip → ℝ} {y : Resolved} {x : E}
open LocalMetric
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3200000
variable {φ : CoordinateSpace 2 → CoordinateSpace 16} {z : CoordinateSpace 2}

def cutAmbient (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (φ : CoordinateSpace 2 → CoordinateSpace 16) (y : Resolved) :=
  axialMetric (cutSliceMetric m P p y) (cutSliceFields m L y) φ

def cutTimeGauge (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (φ : CoordinateSpace 2 → CoordinateSpace 16) (y : Resolved) :=
  axialGauge (cutSliceFields m L y) φ

theorem cut_ambient_eq (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (reg : DifferentiableAt ℝ φ z) (hx : x ∈ ball (p y).center δ) :
    cutAmbient m L φ y (z 1) (insertSlice (z 0) x) =
      ShiftedSlice.assemble (cutSliceMetric m P p y (φ z) x) (cutLift m L φ z 0 y x) 1 ∧
    cutTimeGauge m L φ y (z 1) (insertSlice (z 0) x) =
      insertSlice 0 (cutLift m L φ z 1 y x) := by
  unfold cutAmbient cutTimeGauge axialMetric axialGauge
  rw [spatial_insert]
  exact ⟨congrArg (fun v => ShiftedSlice.assemble (cutSliceMetric m P p y (φ z) x) v 1) (cut_lift_eq m L reg 0 hx),
    congrArg (insertSlice 0) (cut_lift_eq m L reg 1 hx)⟩

theorem cut_ambient_period (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    {c : CoordinateSpace 2} (per : ∀ᶠ v in 𝓝 z, φ (v+c) = φ v)
    (reg : DifferentiableAt ℝ φ z) (reg' : DifferentiableAt ℝ φ (z+c))
    (hx : x ∈ ball (p y).center δ) :
    cutAmbient m L φ y ((z+c) 1) (insertSlice ((z+c) 0) x) =
      cutAmbient m L φ y (z 1) (insertSlice (z 0) x) ∧
    cutTimeGauge m L φ y ((z+c) 1) (insertSlice ((z+c) 0) x) =
      cutTimeGauge m L φ y (z 1) (insertSlice (z 0) x) := by
  obtain ⟨a,b⟩ := cut_ambient_eq m L reg hx
  obtain ⟨d,e⟩ := cut_ambient_eq m L reg' hx
  rw [a,b,d,e,per.self_of_nhds,cut_lift_period m L per reg',cut_lift_period m L per reg']
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 3000000 in
theorem CutResponse.ambient (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ)
    (reg : ContDiffAt ℝ 3 φ z) (hx : x ∈ ball (p y).center δ) :
    let G := cutAmbient m L φ y
    let V := cutTimeGauge m L φ y
    let q := insertSlice (z 0) x
    RegularAt (G (z 1)) q ∧
    (∀ᶠ r in 𝓝 q, depth (G (z 1)) r = 1) ∧ (∀ᶠ t in 𝓝 (z 1), depth (G t) q = 1) ∧
    tangents (G (z 1) q) = cutSliceMetric m P p y (φ z) x ∧
    sliceShift (G (z 1) q) = cutLift m L φ z 0 y x ∧
    V (z 1) q = insertSlice 0 (cutLift m L φ z 1 y x) ∧
    (∀ i, DifferentiableAt ℝ (fun r => V (z 1) r i) q) ∧
    ∀ S : Set ℝ, ∀ i j, HasDerivWithinAt (fun t => G t q i j)
      (physicalRate (cutSliceMetric m P p y) (cutSliceFields m L y) φ z x i j) S (z 1) := by
  have f := s.slice ha hb hu reg hx
  obtain ⟨e,t⟩ := cut_ambient_eq m L (reg.differentiableAt (by norm_num)) hx
  refine ⟨f.ambient.1,f.ambient.2,f.time_depth,?_,?_,t,f.chi,f.rate⟩
  · rw [e,assemble_tangents]
  · rw [e]
    exact assemble_shift ((s.positive hu hx).smul (pow_pos (s.valid y).scale_pos 2))

end Ricci5.Kummer.RealGeometry
