import Ricci5.KummerOrbitMetricEstimate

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


open scoped Matrix.Norms.Operator
theorem prescribed_metric_estimates {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D : ℝ, 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let q := 4*(K*gain a)^2
        (M u).Realizes (relativePeriod a p v) s ∧ (M u).densityClose ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift a p) u ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer a (p + preimageShift a p z)) u ∧
        q < 1/16 ∧
        ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
          let seq := fun n : ℕ => T^[n] originTriple
          (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep (RealGeometry.smoothMetric P) A α γ) ∧
          (∀ n, (M u).WeightedEnergyBall a K (seq n)) ∧
          (M u).OrbitPatches seq ∧ (M u).CapOrbitJets seq a (1/64) H ∧
          (M u).PointwiseSolution A a K q (4*(L*R^60)) H seq ∧
          (M u).ScaledOrbit a θ J seq ∧ (M u).SpatialTriple A a θ B seq ∧
          (M u).CapFrameBound a Z (1/64) ∧ (M u).MetricEstimate A a θ B D seq ∧
          (M u).ClassicalTriple A seq ∧ (M u).ParallelAtlas A seq ∧
          (M u).OrientedMetric A seq ∧ (M u).RicciFlatAtlas A seq ∧
          (M u).WeakModes A seq (RealGeometry.smoothMetric P) ∧
          (M u).KernelModes A seq (RealGeometry.smoothMetric P) ∧
          (∃ X Pp Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X Pp Q ∧
            (M u).PeriodModes A seq Pp Q (relativePeriod a p u) ∧
            ∀ b, (M u).ExceptionalDual b (Pp b)) ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,θ,J,B,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ := prescribed_spatial_triples hc hC
  obtain ⟨m,N,ε,mp,ep,strip⟩ := prescribed_bolt_strip hc hC
  obtain ⟨Z,zp,frame⟩ := uniform_cap_frame mp N
  obtain ⟨D,δ,dp,sp,est⟩ := uniform_metric_estimate bp Z
  refine ⟨min d (c/8),min r (min δ (min 1 ε)),K,L,H,θ,J,B,Z,D,zp,dp,tp,jp,bp,hp,
    lt_min hd (by positivity),lt_min rp (lt_min sp (lt_min one_pos ep)),hk,hl,?_⟩
  intro R hR p band
  obtain ⟨rr,rest⟩ := lt_min_iff.mp hR.2
  obtain ⟨rs,small⟩ := lt_min_iff.mp rest
  have re := (pow_le_of_le_one hR.1.le (lt_min_iff.mp small).1.le
    (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp small).2
  obtain ⟨s,M,P,atlas,info⟩ := fam R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,sc,space,cl,par,ori,ric,weak,ker,modes,per⟩ :=
    info z (ball_subset_ball (min_le_left _ _) hz)
  have k := frame (M z) (pow_pos hR.1 8) (θ:=1/64) ⟨by norm_num,le_rfl⟩
    (strip R hR.1 re p band z (ball_subset_ball (min_le_right _ _) hz) (M z) s h)
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,sc,space,k,
    est R ⟨hR.1,rs⟩ _ h det hn sol k space,cl,par,ori,ric,weak,ker,modes,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
