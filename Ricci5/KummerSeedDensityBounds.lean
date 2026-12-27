import Ricci5.KummerDeterminantSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform amplitude and oscillation of the determinant forcing on the
compact K3. The normalization works for any finite measure of full support,
in particular for the Riemannian volume. -/
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric RealGeometry

def seedError (P : BackgroundScale) := P.a^4*cutoffDerivativeBound/(2*P.S^2)

theorem seedError_eighth {P : BackgroundScale} {R : ℝ} (hR : 0<R) (ha : P.a=R^8) (hS : P.S=R^2) :
    seedError P=cutoffDerivativeBound/2*R^28 := by
  unfold seedError; rw [ha,hS]; field_simp [hR.ne']

theorem seedError_nonneg (P : BackgroundScale) : 0≤seedError P :=
  div_nonneg (mul_nonneg (by positivity) cutoffDerivativeBound_spec.1) (by positivity)

theorem seedError_lt_one (P : BackgroundScale) : seedError P<1 :=
  (div_lt_one (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos P.hS))).mpr P.small

theorem background_density_error (P : BackgroundScale) (y : Resolved) :
    |P.relativeDensity y-1|≤seedError P := by
  obtain ⟨i,p,rfl,h⟩ := active_charts_cover P.fit y
  cases i with
  | window t =>
    rw [P.relativeDensity_exterior h,sub_self,abs_zero]
    exact seedError_nonneg P
  | cap b s =>
    change affineDomain at p
    change |P.relativeDensity (chartParam b s p)-1|≤_
    rw [P.relativeDensity_cap b s p]
    change |Radial.density P.a P.S (radiusSq p.val)-1|≤_
    rcases eq_or_lt_of_le (radiusSq_nonneg p.val) with e|pos
    · rw [←e,(Radial.inner_model P.a P.hS P.hS).2,sub_self,abs_zero]
      exact seedError_nonneg P
    · exact Radial.density_error _ _ P.hS pos cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2

variable [MeasurableSpace Resolved] (P : BackgroundScale) (μ : Measure Resolved)
  [IsFiniteMeasure μ] [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ]

theorem massConstant_error : |massConstant P μ-1|≤seedError P := by
  let e := seedError P
  let D := P.relativeDensity
  let V := ∫ x,(D x)⁻¹ ∂μ
  have hv : 0<V := by
    have h := massConstant_pos P μ
    by_contra! hn
    have nonneg : 0≤V := integral_nonneg (fun x => (inv_pos.mpr (P.relativeDensity_positive x)).le)
    have zero := le_antisymm hn nonneg
    change 0<(∫ _ : Resolved,(1:ℝ) ∂μ)/V at h
    simp [zero] at h
  have hi : Integrable (fun x => (D x)⁻¹) μ :=
    (reciprocal_smooth P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bounds (x : Resolved) : 1-e≤D x ∧ D x≤1+e := by
    have a := abs_le.mp (background_density_error P x)
    change 1-seedError P≤P.relativeDensity x ∧ P.relativeDensity x≤1+seedError P
    constructor <;> linarith [a.1,a.2]
  have lo := integral_mono ((hi.const_mul (1-e))) (integrable_const (1:ℝ) (μ:=μ)) (fun x => by
    change (1-e)*(D x)⁻¹≤1
    rw [←div_eq_mul_inv,div_le_one (P.relativeDensity_positive x)]
    exact (bounds x).1)
  have hi' := integral_mono (integrable_const (1:ℝ) (μ:=μ)) (hi.const_mul (1+e)) (fun x => by
    change 1≤(1+e)*(D x)⁻¹
    rw [←div_eq_mul_inv,one_le_div (P.relativeDensity_positive x)]
    exact (bounds x).2)
  rw [integral_const_mul] at lo hi'
  have left : 1-e≤massConstant P μ := (le_div_iff₀ hv).mpr lo
  have right : massConstant P μ≤1+e := (div_le_iff₀ hv).mpr hi'
  change |massConstant P μ-1|≤e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def scalarSeed (x : Resolved) := massConstant P μ*(P.relativeDensity x)⁻¹-1

theorem scalarSeed_amplitude (small : seedError P≤1/2) (x : Resolved) :
    |scalarSeed P μ x|≤4*seedError P := by
  let D := P.relativeDensity x
  have d := background_density_error P x
  have g := massConstant_error P μ
  have positive : 0<D := P.relativeDensity_positive _
  have lower : 1/2≤D := by
    change 1/2≤P.relativeDensity x
    linarith [(abs_le.mp d).1]
  have den : scalarSeed P μ x=(massConstant P μ-D)/D := by
    unfold scalarSeed D
    field_simp [(P.relativeDensity_positive x).ne']
  have diff := (abs_sub_le (massConstant P μ) 1 D).trans (add_le_add g (by simpa only [abs_sub_comm 1 D] using d))
  rw [den,abs_div,abs_of_pos positive,div_le_iff₀ positive]
  have q := mul_le_mul_of_nonneg_left lower (mul_nonneg (by norm_num : (0:ℝ)≤4) (seedError_nonneg P))
  linarith only [diff,q]

theorem scalarSeed_difference (small : seedError P≤1/2) (x y : Resolved) :
    |scalarSeed P μ x-scalarSeed P μ y|≤6*|P.relativeDensity x-P.relativeDensity y| := by
  let D := P.relativeDensity
  let C := massConstant P μ
  have v (z : Resolved) : 1/2≤D z := by
    change 1/2≤P.relativeDensity z
    linarith [(abs_le.mp (background_density_error P z)).1]
  have cp : 0<C := massConstant_pos P μ
  have up : C≤3/2 := by
    change massConstant P μ≤3/2
    linarith [(abs_le.mp (massConstant_error P μ)).2]
  have xy := mul_pos (P.relativeDensity_positive x) (P.relativeDensity_positive y)
  have f : scalarSeed P μ x-scalarSeed P μ y=C*(D y-D x)/(D x*D y) := by
    unfold scalarSeed C D
    field_simp [(P.relativeDensity_positive x).ne',(P.relativeDensity_positive y).ne']
    ring
  rw [f,abs_div,abs_mul C,abs_of_pos cp,abs_sub_comm (D y),abs_of_pos xy,div_le_iff₀ xy]
  have b := mul_le_mul (v x) (v y) (by norm_num : (0:ℝ)≤1/2) (P.relativeDensity_positive x).le
  calc
    _ ≤ (6*(D x*D y))*|D x-D y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = _ := by change _=6 * |D x-D y| * (D x*D y); ring

end Ricci5.Kummer.Variational
