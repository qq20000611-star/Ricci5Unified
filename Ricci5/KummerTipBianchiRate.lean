import Ricci5.KummerNormalizedGauge
import Ricci5.KummerTipwisePath

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Directional differentiation of the scaled chart metric with all
periods free. The Bianchi operator removes the common normalization
term and retains the derivative of the chosen tip's relative scale. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice
open Schauder.SecondOrder.Change

def tipMetricRate (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (c : (Tip → ℝ) → ℝ) (s : (Tip → ℝ) → Tip → ℝ)
    (u h : Tip → ℝ) (y : Resolved) (x : E) : Square :=
  fun i j => fderiv ℝ (fun v => scaledCharts (tipwisePath P p (s v)) (c v) y x i j) u h

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν δ : ℝ}
    {c : (Tip → ℝ) → ℝ} {s : (Tip → ℝ) → Tip → ℝ} {u : Tip → ℝ}

theorem tipMetricRate_eq (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hits : ∀ t, s u t ∈ ball (1:ℝ) (1/2))
    (dc : DifferentiableAt ℝ c u) (ds : DifferentiableAt ℝ s u)
    (h : Tip → ℝ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    tipMetricRate P p c s u h y x =
      fderiv ℝ c u h • tipwisePath P p (s u) y x +
        c u • (fderiv ℝ s u h (tipAt y) • areaRate P (p y) (s u (tipAt y)) x) := by
  ext i j
  let g : (Tip → ℝ) → ℝ := fun v => areaEntry P (p y) i j (s v (tipAt y),x)
  have dt := (ContinuousLinearMap.proj (tipAt y) : (Tip → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp u
    ds.hasFDerivAt
  have dg := (area_rate_hasDerivAt sm (valid y) le (hits (tipAt y)) hx i j).hasFDerivAt.comp u dt
  have de : fderiv ℝ g u h =
      fderiv ℝ s u h (tipAt y) * areaRate P (p y) (s u (tipAt y)) x i j :=
    congrArg (fun L : (Tip → ℝ) →L[ℝ] ℝ => L h) dg.fderiv
  have d : DifferentiableAt ℝ g u := dg.differentiableAt
  change fderiv ℝ (fun v => c v * g v) u h = fderiv ℝ c u h * g u +
    c u * (fderiv ℝ s u h (tipAt y) * areaRate P (p y) (s u (tipAt y)) x i j)
  rw [fderiv_fun_mul dc d, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, de, add_comm, mul_comm (g u)]

theorem tip_bianchi_rate (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hits : ∀ t, s u t ∈ ball (1:ℝ) (1/2))
    (hc : 0 < c u) (dc : DifferentiableAt ℝ c u) (ds : DifferentiableAt ℝ s u)
    (h : Tip → ℝ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    (p y).scale P ^ (ν+1) • bianchi (scaledCharts (tipwisePath P p (s u)) (c u) y)
        (tipMetricRate P p c s u h y) x =
      fderiv ℝ s u h (tipAt y) • bianchiRows P p ν (s u (tipAt y)) y x := by
  let g := tipwisePath P p (s u) y
  let d := fderiv ℝ s u h (tipAt y)
  let R := areaRate P (p y) (s u (tipAt y))
  let T : MetricField := fun z => d • R z
  have rg : LocalMetric.RegularAt g x := areaPath_regular_at sm valid le (hits (tipAt y)) y x hx
  have dt : EntryDiff T x := fun i j =>
    (area_rate_regular sm (valid y) le (hits (tipAt y)) hx i j).const_mul d
  have eq : tipMetricRate P p c s u h y =ᶠ[𝓝 x]
      fun z => fderiv ℝ c u h • g z + c u • T z := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact tipMetricRate_eq sm valid le hits dc ds h y z hz
  have bc : bianchi (scaledCharts (tipwisePath P p (s u)) (c u) y)
      (tipMetricRate P p c s u h y) x = bianchi g T x := by
    funext j
    exact (bianchi_germ _ eq j).trans
      (congrFun (bianchi_variable_scale (T:=T) rg dt hc (fderiv ℝ c u h)) j)
  have sc : bianchi g T x = d • bianchi g R x :=
    bianchi_scale_germ (c:=d) EventuallyEq.rfl EventuallyEq.rfl
  rw [bc, sc, smul_comm]
  rfl

end Ricci5.Kummer.RealGeometry
