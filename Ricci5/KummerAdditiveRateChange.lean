import Ricci5.KummerTipBianchiRate
import Ricci5.KummerAdditiveCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A fixed coordinate change intertwines the complete directional
variation of the volume-normalized additive family. -/
noncomputable section
open Metric Matrix Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem fixed_congruence_derivative {u : Tip → ℝ} {f g : (Tip → ℝ) → Square}
    {a d : ℝ} {J : Square}
    (df : ∀ i j, DifferentiableAt ℝ (fun v => f v i j) u)
    (dg : ∀ i j, DifferentiableAt ℝ (fun v => g v i j) u)
    (h : Tip → ℝ) (e : ∀ᶠ v in 𝓝 u, a • f v = Jᵀ * (d • g v) * J) :
    a • (Matrix.of fun i j => fderiv ℝ (fun v => f v i j) u h) =
      Jᵀ * (d • (Matrix.of fun i j => fderiv ℝ (fun v => g v i j) u h)) * J := by
  ext i j
  have eq : (fun v => a * f v i j) =ᶠ[𝓝 u]
      (fun v => ∑ k, (∑ l, J l i * (d * g v l k)) * J k j) := by
    filter_upwards [e] with v hv
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply] using
      congrArg (fun B : Square => B i j) hv
  have dl (k l : I) : DifferentiableAt ℝ (fun v => J l i * (d * g v l k)) u :=
    ((dg l k).const_mul d).const_mul (J l i)
  have dk (k : I) : DifferentiableAt ℝ (fun v => ∑ l, J l i * (d * g v l k)) u :=
    DifferentiableAt.fun_sum fun l _ => dl k l
  have val := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) h
  rw [fderiv_const_mul (df i j), fderiv_fun_sum (fun k _ => (dk k).mul_const (J k j)),
    _root_.sum_apply, _root_.smul_apply] at val
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  refine val.trans (Finset.sum_congr rfl ?_)
  intro k _
  rw [fderiv_mul_const (dk k), _root_.smul_apply, smul_eq_mul, mul_comm (J k j),
    fderiv_fun_sum (fun l _ => dl k l), _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [fderiv_const_mul ((dg l k).const_mul d), fderiv_const_mul (dg l k)]
  rfl

theorem additive_rate_change {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {m δ : ℝ} {u : Tip → ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hits : ∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2))
    (dc : DifferentiableAt ℝ (additiveFactor m P) u)
    (ds : DifferentiableAt ℝ (additiveScales m P) u) (h : Tip → ℝ)
    {y z : Resolved} {x x' : E} (hx : x ∈ ball (p y).center δ)
    (hx' : x' ∈ ball (p z).center δ) {a d : ℝ} {J : Square}
    (e : ∀ᶠ v in 𝓝 u, a • additiveCharts m P p v y x =
      Jᵀ * (d • additiveCharts m P p v z x') * J) :
    a • tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h y x =
      Jᵀ * (d • tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h z x') * J := by
  have diff (q : Resolved) (r : E) (hr : r ∈ ball (p q).center δ) (i j : I) :
      DifferentiableAt ℝ (fun v => additiveCharts m P p v q r i j) u := by
    have dt := (ContinuousLinearMap.proj (tipAt q) : (Tip → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp u
      ds.hasFDerivAt
    have dg := (area_rate_hasDerivAt sm (valid q) le (hits (tipAt q)) hr i j).hasFDerivAt.comp u dt
    exact dc.mul dg.differentiableAt
  exact fixed_congruence_derivative (f:=fun v => additiveCharts m P p v y x)
    (g:=fun v => additiveCharts m P p v z x') (diff y x hx) (diff z x' hx') h e

end Ricci5.Kummer.RealGeometry
