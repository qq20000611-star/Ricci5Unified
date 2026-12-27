import Ricci5.KummerClippedQuadratic
import Ricci5.KummerPoissonSeedEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The centered, truncated determinant iteration on the actual smooth
compact Kummer surface. Its contraction coefficient in the trace L²
norm does not depend on any geometric scale. -/
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms Variational CanonicalForm CapMetric DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

def clippedFunction (P : BackgroundScale) (η : ℝ) (f : KummerFunction) : KummerFunction :=
  ⟨clippedDensity P η f, by
    have L := mongeLinear_smooth P f.contMDiff
    have Q := mongeDensity_smooth P f.contMDiff 0
    have S := (show ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ×ℝ => (z.1^2-2*z.2)/η^2) by fun_prop).contMDiff.comp
      (L.prodMk_space Q)
    exact (Radial.cutoff_smooth.contMDiff.comp S).mul Q⟩

def clipMean (P : BackgroundScale) (η : ℝ) (f : KummerFunction) : ℝ :=
  (∫ x,clippedFunction P η f x ∂metricMeasure P)/(∫ _ : Resolved,(1:ℝ) ∂metricMeasure P)

def clippedNext (P : BackgroundScale) (η : ℝ) (f : KummerFunction) : KummerFunction :=
  let w := (centered_linear_correction P (clippedFunction P η f)).choose
  ⟨fun x => iteratedPotential P 1 x+w x,(iteratedPotential P 1).contMDiff.add w.contMDiff⟩

theorem clippedNext_equation (P : BackgroundScale) (η : ℝ) (f : KummerFunction) :
    (∫ x,clippedNext P η f x ∂metricMeasure P)=0 ∧
    ∀ x, mongeLinear P (clippedNext P η f) x=scalarSeed P (metricMeasure P) x+
      clipMean P η f-clippedFunction P η f x := by
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  let u := iteratedPotential P 1
  let w := (centered_linear_correction P (clippedFunction P η f)).choose
  have sol := (centered_linear_correction P (clippedFunction P η f)).choose_spec
  have it (v : KummerFunction) : Integrable (fun x => v x) μ :=
    v.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_,fun x => ?_⟩
  · change (∫ x,u x+w x ∂μ)=0
    rw [integral_add (it u) (it w),show (∫ x,u x ∂μ)=0 from (next_equation P (iteratedPotential P 0)).1,
      show (∫ x,w x ∂μ)=0 from sol.1,add_zero]
  · have lin := mongeLinear_combine P u.contMDiff w.contMDiff 1 1 x
    simp only [one_mul] at lin
    change mongeLinear P (fun y => u y+w y) x=_
    rw [lin,show mongeLinear P u x=_ from first_iterate_linear P x,
      show mongeLinear P w x=clipMean P η f-clippedFunction P η f x from sol.2 x]; ring

private theorem center_square_le {μ : Measure Resolved} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (v : Resolved → ℝ) (hv : Continuous v) :
    let V := ∫ _ : Resolved,(1:ℝ) ∂μ
    let m := (∫ x,v x ∂μ)/V
    (∫ x,(m-v x)^2 ∂μ)≤∫ x,(v x)^2 ∂μ := by
  let V := ∫ _ : Resolved,(1:ℝ) ∂μ
  let m := (∫ x,v x ∂μ)/V
  have vol : 0<V := (show Continuous (fun _ : Resolved => (1:ℝ)) from continuous_const).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => zero_le_one) (x:=bolt 0 Hopf.north) (by norm_num)
  have it {u : Resolved → ℝ} (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : m*V=∫ x,v x ∂μ := div_mul_cancel₀ _ vol.ne'
  have eqn (x : Resolved) : (m-v x)^2=(v x)^2-(2*m)*v x+m^2*1 := by ring
  change (∫ x,(m-v x)^2 ∂μ)≤_
  simp_rw [eqn]
  have iv : Integrable (fun x => (v x)^2) μ := it (hv.pow 2)
  have im : Integrable (fun x => (2*m)*v x) μ := (it hv).const_mul (2*m)
  have ia : Integrable (fun x => (v x)^2-(2*m)*v x) μ := iv.sub im
  have ib : Integrable (fun _ : Resolved => m^2*1) μ := integrable_const _
  rw [integral_add ia ib,integral_sub iv im,integral_const_mul,integral_const_mul,←hm]
  change _-(2*m)*(m*V)+m^2*V≤_
  nlinarith only [mul_nonneg (sq_nonneg m) vol.le]

theorem clippedNext_contraction (P : BackgroundScale) {η : ℝ} (hη : 0<η) (f g : KummerFunction) :
    (∫ x,(mongeLinear P (clippedNext P η g) x-mongeLinear P (clippedNext P η f) x)^2 ∂metricMeasure P)≤
    ((2+4*cutoffDerivativeBound)*η)^2*(∫ x,(mongeLinear P g x-mongeLinear P f x)^2 ∂metricMeasure P) := by
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  let u : KummerFunction := ⟨fun x => g x-f x,g.contMDiff.sub f.contMDiff⟩
  let v := fun x => clippedFunction P η g x-clippedFunction P η f x
  let V := ∫ _ : Resolved,(1:ℝ) ∂μ
  let m := (∫ x,v x ∂μ)/V
  let K := (2+4*cutoffDerivativeBound)*η
  have hM := cutoffDerivativeBound_spec.1
  have hK : 0≤K := by dsimp [K]; positivity
  have it {z : Resolved → ℝ} (hz : Continuous z) : Integrable z μ :=
    hz.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cg := (clippedFunction P η g).contMDiff.continuous
  have cf := (clippedFunction P η f).contMDiff.continuous
  have cv : Continuous v := cg.sub cf
  have mean : m=clipMean P η g-clipMean P η f := by
    dsimp only [m,v,V,clipMean]; rw [integral_sub (it cg) (it cf),sub_div]
  have diff (x : Resolved) : mongeLinear P (clippedNext P η g) x-mongeLinear P (clippedNext P η f) x=m-v x := by
    rw [(clippedNext_equation P η g).2,(clippedNext_equation P η f).2,mean]; dsimp [v]; ring
  have norm (x : Resolved) : (v x)^2≤K^2*hessianEnergy P u x := by
    have E := hessianEnergy_nonneg P u.contMDiff x
    have pt : |v x|≤K*Real.sqrt (hessianEnergy P u x) := clippedDensity_difference P hη f.contMDiff g.contMDiff x
    have sq := pow_le_pow_left₀ (abs_nonneg (v x)) pt 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt E] at sq
  have le := integral_mono (it (cv.pow 2)) ((it (((mongeLinear_smooth P u.contMDiff).continuous.pow 2).sub
    (continuous_const.mul (mongeDensity_smooth P u.contMDiff 0).continuous))).const_mul (K^2)) norm
  change (∫ x,(v x)^2 ∂μ)≤∫ x,K^2*hessianEnergy P u x ∂μ at le
  rw [integral_const_mul,show (∫ x,hessianEnergy P u x ∂μ)=_ from integral_hessianEnergy P u] at le
  have lin (x : Resolved) : mongeLinear P u x=mongeLinear P g x-mongeLinear P f x := by
    have z := mongeLinear_combine P g.contMDiff f.contMDiff 1 (-1) x
    change mongeLinear P (fun y => g y-f y) x=_
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using z
  simp_rw [lin] at le
  simp_rw [diff]
  exact (center_square_le v cv).trans le

end Ricci5.Kummer.RealGeometry
