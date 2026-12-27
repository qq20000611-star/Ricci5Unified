import Ricci5.KummerOrbitMetricRaw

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
theorem prescribed_spatial_metrics {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S : ℕ → ℝ, (∀ n, 0 < S n) ∧
    0 ≤ W ∧ 0 ≤ Y ∧ 0 ≤ N ∧ 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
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
        (∀ n, ‖iteratedFDeriv ℝ n (preimageShift a p - id) u‖ ≤ S n * a^4) ∧
        q < 1/16 ∧
        ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
          let seq := fun n : ℕ => T^[n] originTriple
          (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep (RealGeometry.smoothMetric P) A α γ) ∧
          (∀ n, (M u).WeightedEnergyBall a K (seq n)) ∧
          (M u).OrbitPatches seq ∧ (M u).CapOrbitJets seq a (1/64) H ∧
          (M u).PointwiseSolution A a K q (4*(L*R^60)) H seq ∧
          (M u).ScaledOrbit a θ J seq ∧ (M u).SpatialTriple A a θ B seq ∧
          (M u).CapFrameBound a Z (1/64) ∧ (M u).MetricEstimate A a θ B D seq ∧
          (M u).MetricSpatial A a θ B W seq ∧ (M u).RawSpatial A a θ Y N seq ∧
          (M u).ClassicalTriple A seq ∧ (M u).ParallelAtlas A seq ∧
          (M u).OrientedMetric A seq ∧ (M u).RicciFlatAtlas A seq ∧
          (M u).WeakModes A seq (RealGeometry.smoothMetric P) ∧
          (M u).KernelModes A seq (RealGeometry.smoothMetric P) ∧
          (∃ X Pp Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X Pp Q ∧
            (M u).PeriodModes A seq Pp Q (relativePeriod a p u) ∧
            ∀ b, (M u).ExceptionalDual b (Pp b)) ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    prescribed_metric_estimates hc hC
  obtain ⟨W,δ,wp,δp,normed⟩ := metric_spatial_estimate bp Z
  obtain ⟨I,t,ip,tt,axisBd⟩ := prescribed_axis_bound C
  obtain ⟨Y,N,ρ,yp,np,ρp,raw⟩ := raw_spatial_estimate bp ip Z
  obtain ⟨ε,S,ep,sp,shift⟩ := PeriodChart.shifts (C:=C) one_pos
  refine ⟨min d (1/2),min r (min δ (min ρ (min 1 (min t ε)))),K,L,H,θ,J,B,Z,D,W,Y,N,S,
    sp,wp,yp,np,zp,dp,tp,jp,bp,hp,lt_min hd (by norm_num),
    lt_min rp (lt_min δp (lt_min ρp (lt_min one_pos (lt_min tt ep)))),hk,hl,?_⟩
  intro R hR p band
  obtain ⟨rr,rd,rs,ro,rt,re⟩ := (by simpa only [lt_min_iff] using hR.2 :
    R < r ∧ R < δ ∧ R < ρ ∧ R < 1 ∧ R < t ∧ R < ε)
  have le := pow_le_of_le_one hR.1.le ro.le (by decide : (8:ℕ) ≠ 0)
  have ap := pow_pos hR.1 8
  have pn : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (band b).2)
  obtain ⟨s,M,P,atlas,info⟩ := fam R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,sc,space,frame,met,cl,par,ori,ric,weak,ker,modes,per⟩ :=
    info z (ball_subset_ball (min_le_left _ _) hz)
  have hz' : z ∈ ball (0:Labels) (1/2) := ball_subset_ball (min_le_right _ _) hz
  have axisSmall := axisBd _ ⟨ap,le.trans_lt rt⟩ p pn z hz'
  have rel := (shift _ ⟨ap,le.trans_lt re⟩ p pn z hz').2.2.2.2.2.2
  exact ⟨h,det,hn,sv,sa,rel,sq,T,eq,stay,patches,cap,sol,sc,space,frame,met,
    normed R ⟨hR.1,rd⟩ _ h det hn sol frame space,
    raw R ⟨hR.1,rs⟩ _ axisSmall sol frame space,cl,par,ori,ric,weak,ker,modes,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
