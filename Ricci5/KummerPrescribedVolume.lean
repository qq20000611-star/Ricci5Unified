import Ricci5.KummerVolumeLaw
import Ricci5.KummerVolumeDefect
import Ricci5.KummerActualHomothety
import Ricci5.KummerPeriodVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The sign of the actual volume defect and normalization to an
arbitrary prescribed positive mass on the resolved manifold. -/
noncomputable section
open Bundle Manifold MeasureTheory Metric
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open Concentration

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem actual_volume_formula :
    ∃ V k : ℝ, 0 < V ∧ k < 0 ∧ ∀ P : BackgroundScale, referenceMass P = V ∧
      actualVolume P = V*(1+k*P.a^4) ∧ actualRatio P = 1+k*P.a^4 := by
  obtain ⟨V,k,hv,h⟩ := actual_volume_law
  refine ⟨V,k,hv,?_,h⟩
  obtain ⟨r,hr,small⟩ := small_background_scales
  obtain ⟨P,_,_⟩ := small (r/2) ⟨half_pos hr,half_lt_self hr⟩
  have lt := actualVolume_lt_reference P
  rw [(h P).2.1,(h P).1] at lt
  by_contra! le
  exact lt.not_ge (le_mul_of_one_le_right hv.le
    (le_add_of_nonneg_right (mul_nonneg le (pow_nonneg P.ha.le _))))

def targetRoot (m : ℝ) (P : BackgroundScale) (u : ℝ) :=
  Real.sqrt (actualVolume (periodBackground P u) / m)

def targetFactor (m : ℝ) (P : BackgroundScale) (u : ℝ) :=
  (targetRoot m P u)⁻¹

theorem targetRoot_pos {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : ℝ) :
    0 < targetRoot m P u := Real.sqrt_pos.mpr (div_pos (actualVolume_positive _) hm)

theorem targetFactor_pos {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : ℝ) :
    0 < targetFactor m P u := inv_pos.mpr (targetRoot_pos hm P u)

def prescribedMetric {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : ℝ) :
    SmoothRiemannianMetric realModel Resolved :=
  homotheticMetric (periodBackground P u) _ (targetFactor_pos hm P u)

theorem prescribedMetric_pair {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : ℝ)
    (y : Resolved) (v w : TangentSpace realModel y) :
    (prescribedMetric hm P u).inner y v w =
      targetFactor m P u * (smoothMetric (periodBackground P u)).inner y v w :=
  homotheticMetric_pair _ _ _ _ _ _

def prescribedMeasure {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : ℝ) : Measure Resolved :=
  riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (prescribedMetric hm P u)

theorem prescribedMetric_volume {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : ℝ) :
    (∫ _ : Resolved, (1:ℝ) ∂prescribedMeasure hm P u) = m := by
  rw [prescribedMeasure,prescribedMetric,homothetic_volume]
  change (targetFactor m P u)^2 * actualVolume (periodBackground P u) = m
  have h := actualVolume_positive (periodBackground P u)
  rw [targetFactor,targetRoot,inv_pow,Real.sq_sqrt (div_pos h hm).le,inv_div,
    div_mul_cancel₀ _ h.ne']

theorem targetRoot_profile {m : ℝ} (hm : 0 < m) :
    ∃ c k : ℝ, 0 < c ∧ k < 0 ∧ ∀ P : BackgroundScale, SmallScale P capScaleThreshold →
      ∀ u ∈ closedBall (0:ℝ) (Real.pi/2),
        targetRoot m P u = c * Real.sqrt (1+k*P.a^4*(areaCoordinate u)^4) := by
  obtain ⟨V,k,hv,hk,h⟩ := actual_volume_formula
  refine ⟨Real.sqrt (V/m),k,Real.sqrt_pos.mpr (div_pos hv hm),hk,?_⟩
  intro P sm u hu
  have hit := (areaCoordinate_period sm hu 0 false).1
  rw [targetRoot,(h _).2.1,periodBackground,capScaleChange_a sm hit,mul_pow,
    ← Real.sqrt_mul (div_pos hv hm).le]
  congr 1
  ring

end Ricci5.Kummer.RealGeometry
