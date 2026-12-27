import Ricci5.KummerSecondOrderCorrection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Canonical smooth Poisson iteration for the determinant prescription on
the actual compact Kummer metric. The adjustable coefficient lies along
the reciprocal background density at every step. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

abbrev metricMeasure (P : BackgroundScale) :=
  riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)

def multiplier (P : BackgroundScale) (q : KummerFunction) :=
  (∫ x,q x ∂metricMeasure P)/(∫ x,(P.relativeDensity x)⁻¹ ∂metricMeasure P)

theorem existsUnique_prescribed_linear (P : BackgroundScale) (q : KummerFunction) :
    ∃! v : KummerFunction, (∫ x,v x ∂metricMeasure P)=0 ∧
      ∀ x, mongeLinear P v x=multiplier P q*(P.relativeDensity x)⁻¹-q x := by
  let μ := metricMeasure P
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  have nz : (∫ x,(P.relativeDensity x)⁻¹ ∂μ)≠0 := by
    intro h
    have bad := massConstant_pos P μ
    simp [massConstant,h] at bad
  let c := multiplier P q
  let H : KummerFunction := ⟨fun x => 4*(c*(P.relativeDensity x)⁻¹-q x),
    (show ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ×ℝ => 4*(c*z.1-z.2)) by fun_prop).contMDiff.comp
      ((reciprocal_smooth P).prodMk_space q.contMDiff)⟩
  have hi : Integrable (fun x => (P.relativeDensity x)⁻¹) μ :=
    (reciprocal_smooth P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => q x) μ := q.contMDiff.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hm : (∫ x,H x ∂μ)=0 := by
    change (∫ x,4*(c*(P.relativeDensity x)⁻¹-q x) ∂μ)=0
    rw [integral_const_mul,integral_sub (hi.const_mul _) hj,integral_const_mul]
    rw [show c*(∫ x,(P.relativeDensity x)⁻¹ ∂μ)=∫ x,q x ∂μ from div_mul_cancel₀ _ nz]; ring
  obtain ⟨v,hv,unique⟩ := existsUnique_poisson P H hm
  refine ⟨v,⟨hv.1,?_⟩,?_⟩
  · intro x
    have E := (laplacian_eq_mongeLinear P v x).symm.trans (hv.2 x)
    change 4*mongeLinear P v x=4*(c*(P.relativeDensity x)⁻¹-q x) at E
    linarith
  · intro u hu
    refine unique u ⟨hu.1,?_⟩
    intro x
    rw [laplacian_eq_mongeLinear P u x,hu.2 x]; rfl

def nonlinearDatum (P : BackgroundScale) (f : KummerFunction) : KummerFunction :=
  ⟨fun x => 1+mongeDensity P f 0 x,contMDiff_const.add (mongeDensity_smooth P f.contMDiff 0)⟩

def nextPotential (P : BackgroundScale) (f : KummerFunction) : KummerFunction :=
  (existsUnique_prescribed_linear P (nonlinearDatum P f)).choose

theorem next_equation (P : BackgroundScale) (f : KummerFunction) :
    (∫ x,nextPotential P f x ∂metricMeasure P)=0 ∧ ∀ x,
      mongeLinear P (nextPotential P f) x=
        multiplier P (nonlinearDatum P f)*(P.relativeDensity x)⁻¹-(1+mongeDensity P f 0 x) :=
  (existsUnique_prescribed_linear P (nonlinearDatum P f)).choose_spec.1

theorem nonlinear_iteration_residual (P : BackgroundScale) (f : KummerFunction) (x : Resolved) :
    mongeDensity P (nextPotential P f) 1 x-multiplier P (nonlinearDatum P f)*(P.relativeDensity x)⁻¹=
      mongeDensity P (nextPotential P f) 0 x-mongeDensity P f 0 x := by
  have h := (next_equation P f).2 x
  unfold mongeLinear at h
  linarith only [h]

def iteratedPotential (P : BackgroundScale) : ℕ → KummerFunction
  | 0 => ⟨fun _ => 0,contMDiff_const⟩
  | n+1 => nextPotential P (iteratedPotential P n)

theorem iterate_residual (P : BackgroundScale) (n : ℕ) (x : Resolved) :
    mongeDensity P (iteratedPotential P (n+1)) 1 x-
      multiplier P (nonlinearDatum P (iteratedPotential P n))*(P.relativeDensity x)⁻¹=
        mongeDensity P (iteratedPotential P (n+1)) 0 x-mongeDensity P (iteratedPotential P n) 0 x :=
  nonlinear_iteration_residual P _ x

theorem fixedPoint_equation (P : BackgroundScale) {f : KummerFunction} (h : nextPotential P f=f) (x : Resolved) :
    mongeDensity P f 1 x=multiplier P (nonlinearDatum P f)*(P.relativeDensity x)⁻¹ := by
  have E := nonlinear_iteration_residual P f x
  rw [h,sub_self,sub_eq_zero] at E; exact E

end Ricci5.Kummer.RealGeometry
