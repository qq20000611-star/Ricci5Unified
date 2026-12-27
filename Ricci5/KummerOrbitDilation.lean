import Ricci5.KummerOrbitActiveChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

open private pf_transform from Ricci5.KummerGlobalMongeDensity

def stretchMap (r t : ℝ) : C2 →L[ℝ] C2 :=
  (r • ContinuousLinearMap.id ℝ ℂ).prodMap (t • ContinuousLinearMap.id ℝ ℂ)

theorem stretch_det (r t : ℝ) :
    (stretchMap r t).toLinearMap.det = (r*t)^2 := by
  change LinearMap.det ((r • LinearMap.id (R:=ℝ) (M:=ℂ)).prodMap
    (t • LinearMap.id (R:=ℝ) (M:=ℂ))) = _
  rw [LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_smul,Complex.finrank_real_complex]
  simp [mul_pow]

def zoom (o : C2) (r t : ℝ) (x : C2) := o + stretchMap r t x

theorem zoom_smooth (o : C2) (r t : ℝ) : ContDiff ℝ ∞ (zoom o r t) :=
  contDiff_const.add (stretchMap r t).contDiff

theorem zoom_deriv (o : C2) (r t : ℝ) (x : C2) :
    fderiv ℝ (zoom o r t) x = stretchMap r t := by
  unfold zoom
  rw [fderiv_const_add,(stretchMap r t).fderiv]

theorem zoom_ball (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (δ : ℝ) :
    zoom o r t '' ball 0 δ = rect o (δ*r) (δ*t) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hx
    change dist (o.1 + r • x.1) o.1 < δ*r ∧ dist (o.2 + t • x.2) o.2 < δ*t
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos ht]
    exact ⟨(mul_lt_mul_of_pos_left hx.1 hr).trans_eq (mul_comm _ _),
      (mul_lt_mul_of_pos_left hx.2 ht).trans_eq (mul_comm _ _)⟩
  · intro hz
    change dist z.1 o.1 < δ*r ∧ dist z.2 o.2 < δ*t at hz
    refine ⟨(r⁻¹ • (z.1-o.1),t⁻¹ • (z.2-o.2)),?_,?_⟩
    · rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
      simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,abs_of_pos ht,
        inv_mul_lt_iff₀ hr,inv_mul_lt_iff₀ ht,←dist_eq_norm]
      exact ⟨hz.1.trans_eq (mul_comm _ _),hz.2.trans_eq (mul_comm _ _)⟩
    · change (o.1 + r • r⁻¹ • (z.1-o.1),o.2 + t • t⁻¹ • (z.2-o.2)) = z
      rw [smul_inv_smul₀ hr.ne',smul_inv_smul₀ ht.ne'];simp

/-- Pullback divided by the square root of the real Jacobian. -/
def liftTwo (r t : ℝ) : Two →L[ℝ] Two :=
  (r*t)⁻¹ • ContinuousAlternatingMap.compContinuousLinearMapCLM (stretchMap r t)

theorem liftTwo_eval (r t : ℝ) (B : Two) (u v : C2) :
    liftTwo r t B ![u,v] = (r*t)⁻¹ * B ![stretchMap r t u,stretchMap r t v] := by
  change (r*t)⁻¹ * B (stretchMap r t ∘ ![u,v]) = _
  congr 2
  funext j;fin_cases j <;> rfl

theorem liftTwo_inverse {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (B : Two) :
    liftTwo r⁻¹ t⁻¹ (liftTwo r t B) = B := by
  have e (x : C2) : stretchMap r t (stretchMap r⁻¹ t⁻¹ x) = x := by
    change (r • r⁻¹ • x.1,t • t⁻¹ • x.2) = x
    rw [smul_inv_smul₀ hr.ne',smul_inv_smul₀ ht.ne']
  ext z
  have hz : z = ![z 0,z 1] := by funext i;fin_cases i <;> rfl
  rw [hz,liftTwo_eval,liftTwo_eval,e,e,←mul_inv,inv_inv,mul_inv_cancel_left₀ (mul_pos hr ht).ne']

theorem pf_liftTwo {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (B : Two) :
    formPf (liftTwo r t B) = formPf B := by
  let U : Two := B.compContinuousLinearMap (stretchMap r t)
  have e : formPf U = (stretchMap r t).toLinearMap.det * formPf B := by
    apply pf_transform
    intro v w
    change B (stretchMap r t ∘ ![v,w]) = _
    congr 1
    funext i;fin_cases i <;> rfl
  change formPf ((r*t)⁻¹ • U) = _
  rw [pf_homogeneous,e,stretch_det,inv_pow,inv_mul_cancel_left₀ (by positivity)]

theorem cross_liftTwo {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (B D : Two) :
    formPfCross (liftTwo r t B) (liftTwo r t D) = formPfCross B D := by
  rw [formPfCross,←map_add,pf_liftTwo hr ht,pf_liftTwo hr ht,pf_liftTwo hr ht]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
