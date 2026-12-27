import Ricci5.KummerChartGauge
import Ricci5.KummerDerivTower

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Evaluation of the normalized covector is a bounded linear map on
the weighted space at every point of the open chart. It therefore
commutes with all parameter derivatives on an open interval. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

def chartGaugeCLM (P : BackgroundScale) {p : Resolved → SchauderPatch} (ν α : ℝ)
    (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) :
    WeightedC2 P p ν α δ →L[ℝ] E :=
  let L : WeightedC2 P p ν α δ →ₗ[ℝ] E :=
    ((LinearMap.proj x : (E → E) →ₗ[ℝ] E).comp (patchReadLinear P (p y) ν)).comp
      WeightedC2.toForm
  ((p y).scale P ^ (ν+1))⁻¹ • L.mkContinuous 1 (fun w => by
    rw [one_mul]
    exact (w.bound.localBound y _ (mem_ball.mp hx)).value x (mem_closedBall.mpr le_rfl))

@[simp] theorem chartGaugeCLM_apply (w : WeightedC2 P p ν α δ)
    (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) :
    chartGaugeCLM P (p:=p) ν α y hx w = chartGauge w y x := rfl

theorem chartGauge_iterated {U : Set ℝ} {w : ℝ → WeightedC2 P p ν α δ}
    (hu : IsOpen U) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (n : ℕ)
    {u : ℝ} (hit : u ∈ U) (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) :
    iteratedDeriv n (fun b => chartGauge (w b) y x) u =
      chartGauge (iteratedDeriv n w u) y x := by
  have sm (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv k w) U := by
    induction k with
    | zero => rwa [iteratedDeriv_zero]
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen hu (by simp)
  induction n generalizing u with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have d := ((sm n).contDiffAt (hu.mem_nhds hit)).differentiableAt (by simp)
    have h := (chartGaugeCLM P (p:=p) ν α y hx).hasFDerivAt.comp_hasDerivAt u d.hasDerivAt
    apply HasDerivAt.deriv
    apply h.congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds hit] with b hb
    exact ih hb

end Ricci5.Kummer.RealGeometry
