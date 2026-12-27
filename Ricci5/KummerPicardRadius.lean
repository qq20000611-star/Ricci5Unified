import Ricci5.KummerAllQuadraticScales
import Ricci5.KummerScalarForcingAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform size of the prescribed compact K3 determinant source and
the strict smallness margin for the nonlinear iteration. -/
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

theorem scalar_seed_forcing_eighth {α : ℝ} (hα : 0≤α) (hu : α≤1) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ],
        ScalarForcingBound P (-(1/4):ℝ) α (scalarSeed P μ) (M*R^26) := by
  obtain ⟨r,hr,ready⟩ := eighth_radius_data (show (0:ℝ)<1 by norm_num)
  obtain ⟨H,hH,force⟩ := scalarSeed_forcing (δ:=(-(1/4):ℝ)) (by norm_num) hα hu
  let M := cutoffDerivativeBound
  have m0 : 0≤M := cutoffDerivativeBound_spec.1
  refine ⟨r,1+4*M+H,hr,by positivity,?_⟩
  intro R hR P ha hs _ μ _ _ _
  obtain ⟨one,_,a1,_,se,_⟩ := ready R hR P ha hs
  apply (force P μ a1 se).weaken
  have pow26 : 0≤R^26 := pow_nonneg hR.1.le _
  have pow28 : R^28≤R^26 := by
    rw [show (28:ℕ)=26+2 by decide,pow_add]
    exact mul_le_of_le_one_right pow26 (pow_le_one₀ hR.1.le one)
  have ratio : P.a^4/P.S^3=R^26 := by rw [ha,hs]; field_simp [hR.1.ne']
  rw [seedError_eighth hR.1 ha hs,ratio]
  change 8*(M/2*R^28)+H*R^26≤_
  nlinarith only [mul_le_mul_of_nonneg_left pow28 m0,pow26]

theorem picard_radius (K M : ℝ) {e : ℝ} (he : 0<e) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, R<e ∧ (K/R^21)*(M*R^26)≤1/20 := by
  have cont : Continuous (fun R : ℝ => K*M*R^5) := by fun_prop
  have small : ∀ᶠ R : ℝ in 𝓝 0, K*M*R^5<1/20 := cont.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min e r,lt_min he hr,?_⟩
  intro R hR
  obtain ⟨s,t⟩ := lt_min_iff.mp hR.2
  have bound := inc (show R∈ball (0:ℝ) r by simpa [Real.dist_eq,abs_of_pos hR.1] using t)
  exact ⟨s,(show K/R^21*(M*R^26)=K*M*R^5 by field_simp [hR.1.ne']).trans_le bound.le⟩

end Ricci5.Kummer.Variational
