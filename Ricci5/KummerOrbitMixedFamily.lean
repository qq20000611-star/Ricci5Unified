import Ricci5.KummerOrbitJointSpatial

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
local instance instMixedFamilyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {d : ℝ}

def MixedFamily (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    let F := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    (∀ a < d/2, InteriorOrders X a) ∧ MixedJets X (d/2) ∧ MixedJets F (d/2) ∧
      ∀ p q : C2, MixedJets (fun z => tripleMetric (F z) p q) (d/2)

theorem VariationData.mixed_family {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {P : BackgroundScale}
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (tan : TangentSystem M A T d) (joint : JointCOne M A T d)
    (smooth : SpatiallySmoothFamily M A T d)
    (five : InteriorFiveFamily M T d) : MixedFamily M A T d := by
  intro b act X F
  let W := b.background M A
  have orders (a) (ha : a < d/2) : InteriorOrders X a := by
    have h : InteriorFive X a := five b act a ha
    have hu (i : JointDirections a) : i.1.val ∈ ball (0:Labels) (d/2) :=
      closedBall_subset_ball ha i.1.property
    have m (i : JointDirections a) : i.1.val ∈ closedBall (0:Labels) d :=
      closedBall_subset_closedBall (by linarith : a ≤ d) i.1.property
    have eq (i : JointDirections a) : SpatialEquation W X i.1.val := by
      obtain ⟨_,site,_⟩ := data.cubic b act
      obtain ⟨_,_,_,_,_,_,_,r,det,hn,pos,sm,sol⟩ := data.sol _ (m i)
      exact ⟨fun x => (data.joint _ (m i) b.i b.o b.r b.t x).2,
        site.regular _ (m i),(h.smooth i).diff,
        fun x hx j => (sol.site_closed b hx j).1.2,
        fun x hx => sol.coupled_negative r det hn pos sm b (act _ (m i)) hx,
        fun x hx v => ((tan b act).1 (i.1.val,x) ⟨hu i,hx⟩ v).1⟩
    exact h.all_orders eq (fun i p S hk hs j => ((tan b act).2 _ (hu i) p S hk hs j).1)
  have mx : MixedJets X (d/2) := mixed_of_orders (joint b act).1
    (fun u hu => (smooth b act u hu).1) orders
  have sub : ball (0:Labels) (d/2) ⊆ closedBall (0:Labels) d :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have mw : MixedJets W (d/2) := MixedJets.of_smooth
    (fun z hz => (data.joint _ (sub hz.1) b.i b.o b.r b.t z.2).2)
  have mf : MixedJets F (d/2) := mw.add mx
  refine ⟨orders,mx,mf,?_⟩
  intro p q
  have unit (z : Labels × C2) (hz : z ∈ spatialDomain (d/2)) : UnitWedge (F z) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pt⟩ := data.sol _ (sub hz.1)
    exact unitWedge_of_gram b.i (pt.local_gram b.i b.o b.hr b.ht (act _ (sub hz.1) hz.2))
  apply mf.post (g:=fun Z => canonicalMetric Z p q)
    (fun z hz => (unit z hz).definite.metric_smooth p q)
  intro z hz
  exact congrArg (fun m => m p q) (unit z hz).canonical_eq.symm

open scoped Matrix.Norms.Operator

theorem mixed_jet_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
    interior_nine_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,spatial,cm,tm,four,five,nine,obs,joint,sol,coord⟩ := fam R hr p band
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    tan,coupled,sob,spatial,cm,tm,four,five,nine,data.mixed_family (by positivity) tan cOne spatial five,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking
