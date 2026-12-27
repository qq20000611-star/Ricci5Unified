import Ricci5.KummerHessianEnergy
import Ricci5.KummerGlobalWedgeIntegral

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Global Hermitian Hessian energy and an L¹ stability estimate for the
quadratic determinant. The constants are independent of the Kummer scales. -/
noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem integral_hessianEnergy (P : BackgroundScale) (f : KummerFunction) :
    (∫ x,hessianEnergy P f x ∂metricMeasure P)=∫ x,(mongeLinear P f x)^2 ∂metricMeasure P := by
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  have it {v : Resolved → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Integrable (fun x => (mongeLinear P f x)^2) μ := it ((mongeLinear_smooth P f.contMDiff).continuous.pow 2)
  have hq := (it (mongeDensity_smooth P f.contMDiff 0).continuous).const_mul 2
  change (∫ x,(mongeLinear P f x)^2-2*mongeDensity P f 0 x ∂μ)=∫ x,(mongeLinear P f x)^2 ∂μ
  rw [integral_sub hl hq,integral_const_mul,integral_quadratic_density,mul_zero,sub_zero]

/-- The two bounds concern only the right sides of scalar Poisson
equations. Common changes of either potential by a constant are allowed. -/
theorem quadratic_difference_L1 (P : BackgroundScale) (f g : KummerFunction)
    {t U V : ℝ} (ht : t≠0) (hU : ∀ x, |mongeLinear P f x+mongeLinear P g x| ≤ U)
    (hV : ∀ x, |mongeLinear P f x-mongeLinear P g x| ≤ V) :
    (∫ x, |mongeDensity P f 0 x-mongeDensity P g 0 x| ∂metricMeasure P) ≤
      ((t*U)^2+(t⁻¹*V)^2)/4*(∫ _ : Resolved,(1:ℝ) ∂metricMeasure P) := by
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  let a := t+t⁻¹
  let b := t-t⁻¹
  let combo (u v : ℝ) : KummerFunction := ⟨fun z => u*f z+v*g z,
    ((show ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ => u*z) by fun_prop).contMDiff.comp f.contMDiff).add
      ((show ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ => v*z) by fun_prop).contMDiff.comp g.contMDiff)⟩
  have it {v : Resolved → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have energy (u : KummerFunction) : Integrable (hessianEnergy P u) μ :=
    it (((mongeLinear_smooth P u.contMDiff).continuous.pow 2).sub
      (continuous_const.mul (mongeDensity_smooth P u.contMDiff 0).continuous))
  have lin (u : KummerFunction) : Integrable (fun x => (mongeLinear P u x)^2) μ :=
    it ((mongeLinear_smooth P u.contMDiff).continuous.pow 2)
  have absQ := it (((mongeDensity_smooth P f.contMDiff 0).continuous.sub
    (mongeDensity_smooth P g.contMDiff 0).continuous).abs)
  have polar : (∫ x,8*|mongeDensity P f 0 x-mongeDensity P g 0 x| ∂μ) ≤
      ∫ x,hessianEnergy P (combo a b) x+hessianEnergy P (combo b a) x ∂μ :=
    integral_mono (absQ.const_mul _) ((energy _).add (energy _))
      (fun x => quadratic_difference_energy P f.contMDiff g.contMDiff ht x)
  have sl {u A : ℝ} (bd : |u|≤A) : u^2≤A^2 :=
    (sq_abs u).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) bd 2)
  let W := (t*U)^2+(t⁻¹*V)^2
  have point (x : Resolved) : (mongeLinear P (combo a b) x)^2+(mongeLinear P (combo b a) x)^2≤2*W*1 := by
    have line (u v : ℝ) : mongeLinear P (combo u v) x=u*mongeLinear P f x+v*mongeLinear P g x :=
      mongeLinear_combine P f.contMDiff g.contMDiff u v x
    rw [line,line]
    calc
      _ = 2*t^2*(mongeLinear P f x+mongeLinear P g x)^2+2*(t⁻¹)^2*(mongeLinear P f x-mongeLinear P g x)^2 := by dsimp only [a,b]; ring
      _ ≤ 2*t^2*U^2+2*(t⁻¹)^2*V^2 := add_le_add
        (mul_le_mul_of_nonneg_left (sl (hU x)) (by positivity)) (mul_le_mul_of_nonneg_left (sl (hV x)) (by positivity))
      _ = _ := by dsimp only [W]; ring
  have total := integral_mono ((lin (combo a b)).add (lin (combo b a)))
    ((integrable_const (1:ℝ) (μ:=μ)).const_mul (2*W)) point
  rw [integral_const_mul, integral_add (energy _) (energy _),integral_hessianEnergy,integral_hessianEnergy] at polar
  change (∫ x,(mongeLinear P (combo a b) x)^2+(mongeLinear P (combo b a) x)^2 ∂μ)≤
    ∫ _ : Resolved,2*W*1 ∂μ at total
  rw [integral_add (lin _) (lin _),integral_const_mul] at total
  change (∫ x,|mongeDensity P f 0 x-mongeDensity P g 0 x| ∂μ)≤W/4*(∫ _ : Resolved,(1:ℝ) ∂μ)
  linarith only [polar,total]

end Ricci5.Kummer.RealGeometry
