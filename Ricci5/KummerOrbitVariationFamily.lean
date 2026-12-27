import Ricci5.KummerOrbitVariationCompare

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
theorem chord_cauchy_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S G : ℕ → ℝ, (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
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
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    linearized_balance_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,obs,joint,sol,coord⟩ := fam R hr p band
  refine ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,?_,obs,joint,sol,coord⟩
  let U := closedBall (0:Labels) (d/4)
  let A := fun u => normalizer (R^8) (p+u)
  have sub : U ⊆ ball (0:Labels) d := closedBall_subset_ball (by linarith)
  have sub' : U ⊆ ball (0:Labels) (d/2) := closedBall_subset_ball (by linarith)
  have bal : BalanceFamily M A P U := by
    refine ⟨atlas,isCompact_closedBall _ _,convex_closedBall _ _,
      fun u hu => frame_from_observed hr.1 (obs u (sub' hu)).1,fun u hu => (sol u (sub hu)).1.of_le le_top,?_⟩
    intro u hu
    obtain ⟨_,r,det,hn,_⟩ := (sol u (sub hu)).2.2
    exact ⟨_,_,r,det,hn⟩
  obtain ⟨b,cov,gs,_⟩ := cover
  apply gs.chord_cauchy cov en
  · obtain ⟨B',_,ch⟩ := bal.change_bound
    intro u hu v hv
    obtain ⟨_,r,det,_,sq,_,stay,_,_,pt,_⟩ := (sol v (sub hv)).2.2
    apply (ch u hu v hv).row_bounded r det (fun F => pt.convergence F)
    intro n y
    exact ((stay n).uniform r (pow_pos hr.1 8) y).trans (by linarith only [sq])
  · intro u hu
    obtain ⟨_,r,det,hn,sq,_,_,_,_,pt,_⟩ := (sol u (sub hu)).2.2
    refine ⟨_,_,_,_,_,_,_,r,det,hn,pow_pos hr.1 8,?_,pt⟩
    nlinarith only [sq,sq_abs (K * gain (R^8)),abs_nonneg (K * gain (R^8))]

end Ricci5.Kummer.Forms.IndependentMarking
