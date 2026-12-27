import Ricci5.KummerOrbitNormalFamily
import Ricci5.KummerOrbitExceptionalTensorGram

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
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instTensorPrescribedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator

theorem prescribed_tensor_spatial {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r θ : ℝ, ∃ W : ℕ → ℝ, 0 < d ∧ 0 < r ∧ 0 < θ ∧ (∀ k, 0 ≤ W k) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap), (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let seq := correctionOrbit T u
        (M u).Realizes (relativePeriod a p v) s ∧
        (M u).SpatialModes P A seq (relativePeriod a p u) a θ
          (relativeFloor c) (shiftFactor c C) W := by
  obtain ⟨d,r,θ,W,dp,rp,tp,wp,f⟩ := natural_tensor_family hc hC
  obtain ⟨ε,_,ep,_,shift⟩ := shifts (C:=C) dp
  refine ⟨d/2,min r (min ε 1),θ,W,by positivity,by positivity,tp,wp,?_⟩
  intro R hR p band
  obtain ⟨hr,he,h1⟩ : R < r ∧ R < ε ∧ R < 1 := by simpa only [lt_min_iff] using hR.2
  have re : R^8 < ε := lt_of_le_of_lt (pow_le_of_le_one hR.1.le h1.le (by decide)) he
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun b => (mag_sup _).1.trans (band b).2
  let v := preimageShift (R^8) p
  obtain ⟨s,M,P,T,atlas,reg⟩ := f R ⟨hR.1,hr⟩ p band
  refine ⟨s,M ∘ v,P,T ∘ v,fun u => atlas (v u),?_⟩
  intro u hu
  obtain ⟨hv,_,_,eq,_⟩ := shift (R^8) ⟨pow_pos hR.1 8,re⟩ p np u hu
  obtain ⟨a,b⟩ := reg (v u) hv
  have e : correctedPeriods (R^8) p (v u) = relativePeriod (R^8) p u := by
    unfold correctedPeriods v
    rw [eq]
    rfl
  rw [e] at b
  exact ⟨a,b⟩


theorem prescribed_spatial_gram {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r θ : ℝ, ∃ W L : ℕ → ℝ, 0 < d ∧ 0 < r ∧ 0 < θ ∧ (∀ k, 0 ≤ W k) ∧ (∀ n, 0 ≤ L n) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (G : Labels → ModeIndex → ModeIndex → ℝ),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let seq := correctionOrbit T u
        (M u).Realizes (relativePeriod a p v) s ∧
        (∀ b side j, Integrable ((M u).fundamentalDensity A seq j b side) ∧
          (∫ z : ℂ, (M u).fundamentalDensity A seq j b side z) = relativePeriod a p u b j) ∧
        (M u).ParallelAtlas A seq ∧ (M u).OrientedMetric A seq ∧ (M u).RicciFlatAtlas A seq ∧
        (M u).HasMetricVolume A seq kummerVolume ∧
        ∃ X F Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X F Q ∧
          (M u).PeriodModes A seq F Q (relativePeriod a p u) ∧
          (∀ b, (M u).ExceptionalDual b (F b)) ∧
          (M u).TensorCover A seq Q a θ (relativeFloor c) (shiftFactor c C) W ∧
          (M u).CoreCover A seq Q a (relativeFloor c) (shiftFactor c C) W ∧
          (∃ E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y), ∀ y, (M u).MetricBasis A seq y (E y)) ∧
          (∀ E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y), (∀ y, (M u).MetricBasis A seq y (E y)) →
            (M u).tensorGram A seq Q E = G u) ∧
          ∀ n i l, ‖iteratedFDeriv ℝ n (fun w => G w i l - (if i = l then 1 else 0)) u‖ ≤ L n * a^4 := by
  obtain ⟨d,r,θ,W,dp,rp,tp,wp,f⟩ := prescribed_tensor_spatial hc hC
  choose L lp bd using uniform_trace_jets hC d
  refine ⟨d,r,θ,W,L,dp,rp,tp,wp,lp,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,fam⟩ := f R hr p band
  let G := fun u i l => (if i = l then 1 else 0) + gramPolynomial i l (relativePeriod (R^8) p u)
  have g : RealizesGram (R^8) p d G := by
    intro u hu
    obtain ⟨_,_,_,_,_,_,X,F,Q,data,period,_⟩ := fam u hu
    exact ⟨M u,_,_,_,X,F,Q,data,period,funext fun i => funext fun l => (period.entries i l).symm⟩
  refine ⟨s,M,P,T,G,atlas,?_⟩
  intro u hu
  obtain ⟨h,per,par,ori,ric,⟨_,_,_,_,sol⟩,X,F,Q,data,period,dual,cov,core⟩ := fam u hu
  choose E he using data.metricBasis
  refine ⟨h,per,par,ori,ric,sol.metricVolume,X,F,Q,data,period,dual,cov,core,⟨E,he⟩,?_,
    fun n => bd n _ p (fun b => (band b).2) G g u hu⟩
  intro H hH
  rw [data.tensorGram_eq period.toModeIntegrals H hH]
  exact funext fun i => funext fun l => period.entries i l

end Ricci5.Kummer.Forms.IndependentMarking
