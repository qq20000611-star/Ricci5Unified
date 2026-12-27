import Ricci5.KummerCutAmbient
import Ricci5.KummerSlicePairing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Full neighbourhood compatibility. The neighbourhood is chosen
before the area path and its velocity, and the derivative of the
fibre coordinate change acts on the full space-time construction. -/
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

theorem CutResponse.ambient_overlap (s : CutResponse hm ρ C L)
    {q : Resolved} {F : E → E} (hx : x ∈ ball (p y).center δ)
    (hy : F x ∈ ball (p q).center δ) (tr : PatchPair P p y q F x) :
    ∀ᶠ r in 𝓝 x, ∀ (φ : CoordinateSpace 2 → CoordinateSpace 16) (z : CoordinateSpace 2),
      tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ → DifferentiableAt ℝ φ z →
      let T := axialTransport (jac F r)
      (∀ v, T v = insertSlice (v 0) (fderiv ℝ F r (tailCov (d:=4) v))) ∧
      T (cutTimeGauge m L φ y (z 1) (insertSlice (z 0) r)) =
        cutTimeGauge m L φ q (z 1) (insertSlice (z 0) (F r)) ∧
      ∀ v w, v ⬝ᵥ (cutAmbient m L φ y (z 1) (insertSlice (z 0) r) *ᵥ w) =
        T v ⬝ᵥ (cutAmbient m L φ q (z 1) (insertSlice (z 0) (F r)) *ᵥ T w) := by
  have ov : UniformAdditiveOverlap m P p ν α δ ρ :=
    uniform_additive_overlap hm s.small s.valid s.radius s.size s.hits (by
      intro u hu
      exact ⟨(s.factor.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp),
        (s.scales.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)⟩)
  have met := additive_metric_pair (m:=m) s.small s.valid s.radius s.size hx hy tr.1 tr.2
  filter_upwards [tr.interior hx hy,ov y x hx q F hy tr,met] with r hr fields g
  intro φ z hu reg T
  have changeV (a : Fin 2) : jac F r *ᵥ cutLift m L φ z a y r = cutLift m L φ z a q (F r) :=
    (fields _ hu 0 (responseForm L (tipParameter ∘ φ) z (Pi.single a 1))).1
  have a : (cutSliceMetric m P p y (φ z) r).PosDef :=
    (s.positive hu hr.1).smul (pow_pos (s.valid y).scale_pos 2)
  have b : (cutSliceMetric m P p q (φ z) (F r)).PosDef :=
    (s.positive hu hr.2.1).smul (pow_pos (s.valid q).scale_pos 2)
  obtain ⟨gy,ty⟩ := cut_ambient_eq m L reg hr.1
  obtain ⟨gq,tq⟩ := cut_ambient_eq m L reg hr.2.1
  rw [ty,tq,gy,gq]
  refine ⟨axialTransport_derivative (hr.2.2.1.differentiableAt (by norm_num)),?_,
    slice_pairing_transport a b (g _ (s.hits _ hu)) (changeV 0)⟩
  exact congrArg (insertSlice 0) (changeV 1)

end Ricci5.Kummer.RealGeometry
