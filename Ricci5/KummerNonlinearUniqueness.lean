import Ricci5.KummerDeterminantMass
import Ricci5.KummerPotentialHermitian
import DifferentialGeometry.Analysis.Elliptic.Poisson

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Global uniqueness of a normalized positive solution of a prescribed
determinant on the actual compact Kummer surface. -/
noncomputable section
open Bundle Manifold MeasureTheory Function Set Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms CapMetric MetricRigidity DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

private theorem combine_potentials (P : BackgroundScale) (f g : KummerFunction) (x : Resolved) :
    let F := P.frame x
    formPfCross (potentialForm P F f) (potentialForm P F g)=
      (mongeDensity P (fun y => f y+g y) 2 x-mongeDensity P f 1 x-mongeDensity P g 1 x)*formPf (baseForm P F) := by
  let F := P.frame x
  have nz : formPf (baseForm P F)≠0 := by rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P _ _).ne'
  dsimp only
  change _=(_-_-_)*formPf (baseForm P F)
  unfold mongeDensity densityInFrame
  rw [exactKahler_add f.contMDiff g.contMDiff]
  change _=(formPf (2 • baseForm P F+(exactKahlerChart F f+exactKahlerChart F g))/formPf (baseForm P F)-
      formPf (1 • baseForm P F+exactKahlerChart F f)/formPf (baseForm P F)-
      formPf (1 • baseForm P F+exactKahlerChart F g)/formPf (baseForm P F))*formPf (baseForm P F)
  rw [show (2:ℝ) • baseForm P F+(exactKahlerChart F f+exactKahlerChart F g)=
    potentialForm P F f+potentialForm P F g by unfold potentialForm; rw [two_smul]; abel]
  simp only [one_smul,formPfCross,potentialForm] at *
  field_simp [nz]
  rfl

/-- On a connected compact K3, two smooth positive potentials with the
same pointwise determinant and the same mean coincide. -/
theorem eq_of_same_positive_determinant (P : BackgroundScale) (f g : KummerFunction)
    (hf : PositivePotential P f) (hg : PositivePotential P g)
    (hd : ∀ x, mongeDensity P f 1 x=mongeDensity P g 1 x)
    (hm : (∫ x,f x ∂metricMeasure P)=∫ x,g x ∂metricMeasure P) : f=g := by
  let μ := metricMeasure P
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  let fg : KummerFunction := ⟨fun x => f x+g x,f.contMDiff.add g.contMDiff⟩
  let E := fun x => mongeDensity P fg 2 x-3*mongeDensity P f 1 x-mongeDensity P g 1 x
  let A (u : KummerFunction) (x : Resolved) := hermitianCoefficients (potentialForm P (P.frame x) u)
  let D (x : Resolved) := formPf (baseForm P (P.frame x))
  have pos (x : Resolved) : 0<D x := by unfold D; rw [baseForm_pf]; exact Wirtinger.chart_hessian_det_pos P _ _
  have eqdet (x : Resolved) : (A g x).determinant=(A f x).determinant := by
    change (hermitianCoefficients (potentialForm P (P.frame x) g)).determinant=
      (hermitianCoefficients (potentialForm P (P.frame x) f)).determinant
    rw [corrected_determinant P g.contMDiff,corrected_determinant P f.contMDiff,hd x]
  have id (x : Resolved) : E x*D x=mixed (A f x) (A g x)-2*(A f x).determinant := by
    have c := combine_potentials P f g x
    dsimp only at c
    rw [mixed_hermitian (potential_hermitian P f.contMDiff _) (potential_hermitian P g.contMDiff _)] at c
    have b := corrected_determinant P f.contMDiff x
    change mixed (A f x) (A g x)=(mongeDensity P fg 2 x-mongeDensity P f 1 x-mongeDensity P g 1 x)*D x at c
    change (A f x).determinant=mongeDensity P f 1 x*D x at b
    unfold E; rw [c,b]; ring
  have nonneg (x : Resolved) : 0≤E x := by
    have h := (mixed_rigidity _ _ (hf x) (hg x) (eqdet x)).1
    have ub := sub_nonneg.mp h
    change 1 ≤ mixed (A f x) (A g x)/(2*(A f x).determinant) at ub
    have h' := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (hf x).2)).mp ub
    exact nonneg_of_mul_nonneg_left (by rw [id]; linarith) (pos x)
  have cont (u : KummerFunction) (s : ℝ) := (mongeDensity_smooth P u.contMDiff s).continuous
  have cE : Continuous E := ((cont fg 2).sub (continuous_const.mul (cont f 1))).sub (cont g 1)
  have it (u : KummerFunction) (s : ℝ) : Integrable (mongeDensity P u s) μ :=
    (cont u s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mass (u : KummerFunction) (s : ℝ) : (∫ x,mongeDensity P u s x ∂μ)=s^2*(∫ _ : Resolved,(1:ℝ) ∂μ) := by
    simpa only [one_mul] using determinant_total_volume P u s 1
  have iz : (∫ x,E x ∂μ)=0 := by
    have ab : Integrable (fun x => mongeDensity P fg 2 x-3*mongeDensity P f 1 x) μ := (it fg 2).sub ((it f 1).const_mul _)
    unfold E
    rw [integral_sub ab (it g 1),integral_sub (it fg 2) ((it f 1).const_mul _),integral_const_mul,mass,mass,mass]; ring
  have allzero : E=fun _ => 0 := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae
    (.of_forall nonneg) (cE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp iz) cE continuous_const
  have coeff (x : Resolved) : A f x=A g x := by
    apply (mixed_rigidity _ _ (hf x) (hg x) (eqdet x)).2.mp
    have h := id x
    rw [congrFun allzero x,zero_mul] at h
    have ne := (mul_pos (by norm_num : (0:ℝ)<2) (hf x).2).ne'
    unfold excess
    rw [(sub_eq_zero.mp h.symm),div_self ne,sub_self]
  have quad (x : Resolved) : mongeDensity P f 0 x=mongeDensity P g 0 x := by
    let F := P.frame x
    let B := baseForm P F
    let u := exactKahlerChart F f
    let v := exactKahlerChart F g
    have cu : hermitianCoefficients u=hermitianCoefficients v := by
      have eqn := coeff x
      change hermitianCoefficients (B+u)=hermitianCoefficients (B+v) at eqn
      apply Form.ext
      · simpa only [hermitianCoefficients,upperEntry,ContinuousAlternatingMap.add_apply,add_right_inj] using congrArg Form.a eqn
      · simpa only [hermitianCoefficients,upperEntry,ContinuousAlternatingMap.add_apply,add_right_inj] using congrArg Form.b eqn
      · apply Complex.ext
        · simpa only [hermitianCoefficients,upperEntry,ContinuousAlternatingMap.add_apply,add_right_inj] using congrArg (fun a : Form => a.off.re) eqn
        · simpa only [hermitianCoefficients,upperEntry,ContinuousAlternatingMap.add_apply,add_right_inj] using congrArg (fun a : Form => a.off.im) eqn
    unfold mongeDensity densityInFrame
    simp only [zero_smul,zero_add]
    change formPf u/formPf B=formPf v/formPf B
    have hu : formPf u=(hermitianCoefficients u).determinant :=
      formPf_hermitian (ddc_hermitian (smooth_inCoordinates f.contMDiff F))
    have hv : formPf v=(hermitianCoefficients v).determinant :=
      formPf_hermitian (ddc_hermitian (smooth_inCoordinates g.contMDiff F))
    rw [hu,hv,cu]
  apply DifferentialGeometry.Analysis.Laplacian.eq_of_laplacian_eq_of_integral_eq (smoothMetric P)
  · intro x
    rw [laplacian_eq_mongeLinear,laplacian_eq_mongeLinear,mongeLinear,mongeLinear,hd x,quad x]
  · exact hm
end Ricci5.Kummer.RealGeometry
