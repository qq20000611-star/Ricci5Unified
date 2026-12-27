import Ricci5.KummerOrbitScaleBounds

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
local instance instScaleFamilyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator

theorem weighted_spatial_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S G E F : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ (∀ n, 0 ≤ F n) ∧ (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
    0 ≤ W ∧ 0 ≤ Y ∧ 0 ≤ N ∧ 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ u, (M u).atlas = P) ∧
      EnergyLipschitz M T (closedBall (0:Labels) (d/4)) ∧
      CorrectionContinuous T (closedBall (0:Labels) (d/4)) ∧
      (∀ y : Resolved, ∃ b : ModeSite, y ∈ b.region ∧
        ∀ v ∈ closedBall (0:Labels) (d/4), b.active (M v)) ∧
      ExactContinuous M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) ∧
      (∀ b : ModeSite, ∀ i : ℕ, i ≤ 3 → ContinuousOn (fun z : Labels × C2 =>
        iteratedFDeriv ℝ i (b.correction (correctionOrbit T z.1)) z.2)
          (closedBall (0:Labels) (d/4) ×ˢ modeBall)) ∧
      ExactJets M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) ∧
      (∃ b, CommonCover M (closedBall (0:Labels) (d/4)) b ∧
        GlobalSecants M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) b ∧
        IntegratedSecants M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) b) ∧
      ChordCauchy M T (closedBall (0:Labels) (d/4)) ∧
      (∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) (d/4), b.active (M u)) →
        ∃ X : Labels → b.Ltwo,
          (∀ u ∈ closedBall (0:Labels) (d/4), b.reads (X u) (correctionOrbit T u)) ∧
          UniformChords X (closedBall (0:Labels) (d/4)) ∧
          ContDiffOn ℝ 1 X (ball (0:Labels) (d/4))) ∧
      VariationData M (fun v => normalizer (R^8) (p+v)) T P (closedBall (0:Labels) (d/4)) ∧
      JointCOne M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      TangentSystem M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      CoupledFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      SobolevFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      SpatiallySmoothFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      CorrectionMassFamily M T (d/4) ∧
      TangentMassFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      InteriorFourFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      InteriorFiveFamily M T (d/4) ∧
      InteriorNineFamily M T (d/4) ∧
      MixedFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      (∀ u ∈ ball (0:Labels) (d/2), ContDiffAt ℝ ∞ (observedFrame R ∘ M) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (observedFrame R ∘ M) u‖ ≤ G n) ∧
      (∀ u ∈ ball (0:Labels) (d/2),
        let A := fun v => normalizer (R^8) (p+v)
        let seq := fun n : ℕ => (T u)^[n] originTriple
        JointInputs M u ∧ JointModel M A u ∧
        SmoothComparison M A u seq (fun v => (M v).scaledFrame) (R^8) θ Y N ∧
        SmoothComparison M A u seq (fun v => (M v).approximateTriple (A v)) (R^8) θ B W) ∧
      (∀ u ∈ ball (0:Labels) d,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer (R^8) (p+z)) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (forwardShift (R^8) p - id) u‖ ≤ S n * (R^8)^4) ∧
        (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) ∧
      (∀ u ∈ ball (0:Labels) (min (d/8) (c/4)),
        (M u).ScaleComparison (normalizer (R^8) (p+u)) (correctionOrbit T u) (R^8) θ E F) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    joint_smooth_family hc hC
  let m := Real.sqrt (c/4 / Real.pi)
  have mp : 0 < m := by unfold m; positivity
  have vp : 0 < shiftFactor c C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε,E,F,ep,pe,pf,all⟩ := scale_constants mp vp B
  obtain ⟨ρ,pp,small⟩ := gain_small B 1 ep
  have kl : 0 < coreRadius := coreRadius_pos
  refine ⟨d,min r (min ρ (min coreRadius m)),K,L,H,θ,J,B,Z,D,W,Y,N,S,G,E,F,pe,pf,
    gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,lt_min rp (lt_min pp (lt_min kl mp)),hk,hl,?_⟩
  intro R hr p band
  obtain ⟨rr,rest⟩ := lt_min_iff.mp hr.2
  obtain ⟨rs,more⟩ := lt_min_iff.mp rest
  obtain ⟨rc,rm⟩ := lt_min_iff.mp more
  have ap := pow_pos hr.1 8
  have ra : R^8 ≤ R := pow_le_of_le_one hr.1.le (rc.le.trans core_le_one) (by decide)
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,coord⟩ := fam R ⟨hr.1,rr⟩ p band
  refine ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,?_,coord⟩
  intro u hu
  obtain ⟨ud,uc⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hu)
  have uh : u ∈ ball (0:Labels) d := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨_,h,det,hn,_,_,_,_,_,point,_,spat,_⟩ := (sol u uh).2.2
  have strip (b) : ((M u).tip b).scale.a ∈ Icc (m*R^8) (shiftFactor c C*R^8) := by
    refine ⟨?_,(scale_strip hc hr.1 band uc.le h b).1⟩
    have low : c/4 ≤ magnitude (p b + u b) := by
      apply le_trans _ (mag_sup _).1
      have t := norm_sub_le (p b+u b) (u b)
      rw [add_sub_cancel_right] at t
      linarith only [t,(norm_le_pi_norm u b).trans uc.le,(band b).1,(mag_sup (p b)).2]
    rw [((M u).ratios hr.1 h b).1,mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right low Real.pi_pos.le)) ap.le
  exact smooth.scale_comparison atlas (mem_ball_zero_iff.mpr (by linarith)) h det hn
    ap (ra.trans rc.le) (ra.trans rm.le) strip bp (small R ⟨hr.1,rs⟩).1.le point spat all

end Ricci5.Kummer.Forms.IndependentMarking
