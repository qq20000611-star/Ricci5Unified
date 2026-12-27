import Ricci5.KummerGeometricPoisson
import Ricci5.KummerPhysicalMonge
import Ricci5.KummerMongePolarization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the smooth resolved K3 the determinant equation has genuine smooth
first and second corrections at each admissible scale. All cubic and
quartic terms below are the actual residual. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

abbrev KummerFunction := C^∞⟮realModel, Resolved; ℝ⟯

theorem centered_linear_correction (P : BackgroundScale) (v : KummerFunction) :
    let μ := riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
    let m := (∫ x, v x ∂μ)/(∫ _ : Resolved, (1:ℝ) ∂μ)
    ∃ w : KummerFunction, (∫ x, w x ∂μ)=0 ∧ ∀ x, mongeLinear P w x=m-v x := by
  let μ := riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  let V := ∫ _ : Resolved,(1:ℝ) ∂μ
  let m := (∫ x, v x ∂μ)/V
  have nz : V≠0 := by
    have hne : μ Set.univ≠0 := isOpen_univ.measure_ne_zero _ ⟨bolt 0 Hopf.north,Set.mem_univ _⟩
    have htop : μ Set.univ≠⊤ := measure_ne_top _ _
    dsimp [V]; rw [integral_const,smul_eq_mul,mul_one]; exact (ENNReal.toReal_pos hne htop).ne'
  let q : KummerFunction := ⟨fun x => 4*(m-v x),
    (show ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 4*(m-t)) by fun_prop).contMDiff.comp v.contMDiff⟩
  have hi : Integrable (fun x => v x) μ := v.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq : (∫ x, q x ∂μ)=0 := by
    change (∫ x, 4*(m-v x) ∂μ)=0
    rw [integral_const_mul,integral_sub (integrable_const _) hi]
    have cm : (∫ _ : Resolved,m ∂μ)=m*V := by simp [V,integral_const,smul_eq_mul,mul_comm]
    rw [cm,show m*V=∫ x, v x ∂μ from div_mul_cancel₀ _ nz]; ring
  obtain ⟨w,hw,_⟩ := existsUnique_poisson P q hq
  refine ⟨w,hw.1,fun x => ?_⟩
  have hx := (laplacian_eq_mongeLinear P w x).symm.trans (hw.2 x)
  change 4*mongeLinear P w x=4*(m-v x) at hx
  linarith

theorem smooth_two_step_correction (P : BackgroundScale) :
    let μ := riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
    ∃ u v : KummerFunction, (∫ x, u x ∂μ)=0 ∧ (∫ x, v x ∂μ)=0 ∧
      let m := (∫ x, mongeDensity P u 0 x ∂μ)/(∫ _ : Resolved, (1:ℝ) ∂μ)
      ∀ (t : ℝ) (x : Resolved),
        mongeDensity P (fun y => t*u y+t^2*v y) 1 x =
          1+t*(massConstant P μ*(P.relativeDensity x)⁻¹-1)+t^2*m+
          t^3*mixedDensity P u v x+t^4*mongeDensity P v 0 x := by
  let μ := riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  obtain ⟨u,hu,_⟩ := existsUnique_determinantCorrection P
  let q : KummerFunction := ⟨mongeDensity P u 0,mongeDensity_smooth P u.contMDiff 0⟩
  obtain ⟨v,hv,lv⟩ := centered_linear_correction P q
  refine ⟨u,v,hu.1,hv,?_⟩
  dsimp only
  intro t x
  have L := (laplacian_eq_mongeLinear P u x).symm.trans (hu.2 x)
  have first : mongeLinear P u x=massConstant P μ*(P.relativeDensity x)⁻¹-1 := by linarith
  rw [monge_two_potentials P u.contMDiff v.contMDiff,first,lv]
  change _=1+t*(massConstant P μ*(P.relativeDensity x)⁻¹-1)+t^2*((∫ y, q y ∂μ)/(∫ _ : Resolved,(1:ℝ) ∂μ))+
    t^3*mixedDensity P u v x+t^4*mongeDensity P v 0 x
  change 1^2+1*t*(massConstant P μ*(P.relativeDensity x)⁻¹-1)+1*t^2*((∫ y, q y ∂μ)/(∫ _ : Resolved,(1:ℝ) ∂μ)-q x)+
    t^2*q x+t*t^2*mixedDensity P u v x+(t^2)^2*mongeDensity P v 0 x=_
  ring

end Ricci5.Kummer.RealGeometry
