import Ricci5.KummerCutAmbient
import Ricci5.ShiftedSliceRealization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compare the strain tensors with the unique weighted responses. The metric scale is essential for the physical tensor. -/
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
open LocalMetric.OrthogonalSlice (lieMetric fibreRicci)

theorem lie_metric_factor (g : SecondOrder.MetricField) (V : E → E)
    (c : ℝ) (x : E) (i j : I) :
    lieMetric (fun r => c • g r) V x i j = c * lieMetric g V x i j := by
  simp only [lieMetric,Matrix.smul_apply,smul_eq_mul,partial_scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def cutHorizontal (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (φ : CoordinateSpace 2 → CoordinateSpace 16) (z : CoordinateSpace 2)
    (a : Fin 2) (y : Resolved) :=
  additiveHorizontal m (tipParameter (φ z))
    (fderiv ℝ (tipParameter ∘ φ) z (Pi.single a 1))
    (responseForm L (tipParameter ∘ φ) z (Pi.single a 1)) y

theorem CutResponse.path_tensor (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ)
    (reg : ContDiffAt ℝ 3 φ z) (hx : x ∈ ball (p y).center δ) (a : Fin 2) :
    pathTensor (modes (cutSliceMetric m P p y) (cutSliceFields m L y)) φ z a x =
      (p y).scale P ^ 2 • cutHorizontal m L φ z a y x := by
  have H := (s.slice ha hb hu reg hx).markedPoint
  have d := reg.differentiableAt (by norm_num)
  have dv : DifferentiableAt ℝ (tipParameter ∘ φ) z :=
    (tipParameter_smooth.contDiffAt.differentiableAt (by simp)).comp z d
  let g := additiveCharts m P p (tipParameter (φ z)) y
  let c := (p y).scale P ^ 2
  have lift : pathLift (cutSliceFields m L y) φ z a =ᶠ[𝓝 x] cutLift m L φ z a y :=
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ h => cut_lift_eq m L d a h
  ext i j
  rw [← modes_lift H.phase H.param H.spatial,lie_germ EventuallyEq.rfl lift]
  change partialDeriv (fun v => c * additiveCharts m P p (tipParameter (φ v)) y x i j) a z -
    lieMetric (fun r => c • g r) (cutLift m L φ z a y) x i j =
    c * cutHorizontal m L φ z a y x i j
  rw [partial_scale,lie_metric_factor,← mul_sub]
  have e := s.metric_rate (φ:=tipParameter ∘ φ) hu dv (Pi.single a 1) hx
  exact congrArg (fun A : Square => c * (A i j - lieMetric g (cutLift m L φ z a y) x i j)) e

end Ricci5.Kummer.RealGeometry
