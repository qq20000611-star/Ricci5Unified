import Ricci5.KummerOrbitVariationSeed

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
local instance instWeightedVariationTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator

theorem weighted_variation_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ U : ℝ, ∃ S G E F J₁ : ℕ → ℝ, 0 ≤ U ∧ (∀ n, 0 ≤ J₁ n) ∧ (∀ n, 0 ≤ E n) ∧ (∀ n, 0 ≤ F n) ∧ (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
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
      (∀ u ∈ ball (0:Labels) (min (d/8) (c/4)),
        VariationSeed M (fun w => normalizer (R^8) (p+w)) T u (relativeFloor c) (shiftFactor c C)
          R θ U J₁ ∧ VariationCover M T u R θ U) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,E,F,pe,pf,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    weighted_spatial_family hc hC
  obtain ⟨ε,ep,orders⟩ := background_rate_orders hd (relativeFloor_pos hc) C (shiftFactor c C)
  choose J₁ j₁ bd using orders
  have mt : 0 < min θ (1/64) := lt_min tp (by norm_num)
  obtain ⟨t,U,l,up,est⟩ := relative_response_seed hc hC mt K L (J₁ 0) hl (j₁ 0)
  refine ⟨d,min r (min ε t),K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E,F,J₁,up,j₁,pe,pf,
    gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,lt_min rp (lt_min ep l),hk,hl,?_⟩
  intro R hr p band
  obtain ⟨rr,rest⟩ := lt_min_iff.mp hr.2
  obtain ⟨re,rt⟩ := lt_min_iff.mp rest
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,coord⟩ := fam R ⟨hr.1,rr⟩ p band
  refine ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,?_,coord⟩
  intro u hu
  obtain ⟨ud,uc⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hu)
  have small : u ∈ ball (0:Labels) (d/4/2) := mem_ball_zero_iff.mpr (by linarith)
  have mid : u ∈ ball (0:Labels) (d/2) := mem_ball_zero_iff.mpr (by linarith)
  have big : u ∈ ball (0:Labels) d := mem_ball_zero_iff.mpr (by linarith)
  have real (w : Labels) (hw : w ∈ ball (0:Labels) d) :
      (M w).Realizes (relativePeriod (R^8) p w) s := (sol w hw).2.2.2.1
  have event : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s :=
    Eventually.mono (isOpen_ball.mem_nhds big) real
  let A := fun w => normalizer (R^8) (p+w)
  have norm : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr fun i =>
    (mag_sup _).1.trans (band i).2
  have rate (n) (v : Labels) (hv : ‖v‖ ≤ 1) :=
    bd n R ⟨hr.1,re⟩ M s p u v norm mid hv real (joint u mid).2.1
  have seed : VariationSeed M A T u (relativeFloor c) (shiftFactor c C) R θ U J₁ := by
    intro b em ea er v hv
    refine ⟨fun n => rate n v hv b em er,?_⟩
    intro wide
    exact est R ⟨hr.1,rt⟩ (by positivity) band small uc atlas event (sol u big).2.2
      data cOne tan spatial mixed v hv
      (fun z ez rz => rate 0 v hv z ez rz 0 (mem_ball_self (by norm_num)) [] (by simp [Short]) le_rfl)
      b em ea er wide
  obtain ⟨_,h,det,hn,_,_,_,_,_,_,_,spat,_⟩ := (sol u big).2.2
  exact ⟨seed,seed.cover hr.1 tp h det hn (relative_scale_band hc hr.1 band uc.le h) spat⟩

end Ricci5.Kummer.Forms.IndependentMarking
