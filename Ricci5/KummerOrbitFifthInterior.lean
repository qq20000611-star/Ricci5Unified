import Ricci5.KummerOrbitBoundedSlices

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 170000
local instance instFifthInteriorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {a d : ℝ} {W X : Labels × C2 → ChartTriple}

structure InteriorFive (X : Labels × C2 → ChartTriple) (a : ℝ) : Prop extends InteriorFour X a where
  compact : CompactJets (fun i : JointDirections a => fun x => X (i.1.val,x)) 4
  variation : UniformMass (fun i : JointDirections a => familyTangent X i) 4

theorem InteriorFive.bounds (h : InteriorFive X a) :
    UniformJetSup (fun i : JointDirections a => fun x => X (i.1.val,x)) 4 ∧
    UniformMass (fun i : JointDirections a => familyTangent X i) 4 ∧
    UniformMass (fun i : closedBall (0:Labels) a => fun x => X (i.val,x)) 5 := by
  refine ⟨h.compact.sup (fun i => (h.smooth i).smooth),h.variation,
    UniformMass.from_tangent ?_ h.four h.variation⟩
  intro u hu
  exact (h.smooth (⟨u,hu⟩,⟨0,by simp⟩)).diff

theorem InteriorFour.upgrade (h : InteriorFour X a)
    (e : ∀ i : JointDirections a, SpatialEquation W X i.1.val)
    (weak : ∀ i : JointDirections a, ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun x => fderiv ℝ X (i.1.val,x) (p,0) j))
    (cp : CompactJets (fun i : JointDirections a => fun x => X (i.1.val,x)) 4) :
    InteriorFive X a := by
  have cu : Continuous (fun i : JointDirections a => i.1.val) := by fun_prop
  have cv : Continuous (fun i : JointDirections a => i.2.val) := by fun_prop
  refine ⟨h,cp,compact_tangent_gain (W:=W) (X:=X) cu cv e h.smooth weak h.jets cp ?_⟩
  intro r hr
  obtain ⟨D,dp,low⟩ := h.tangent r hr
  exact ⟨D,dp,fun i l hs hl => low i l hs (by omega)⟩

def InteriorFiveFamily (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    ∀ a < d/2, InteriorFive (fun z => b.correction (correctionOrbit T z.1) z.2) a


theorem VariationData.interior_five {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {P : BackgroundScale}
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (tan : TangentSystem M A T d) (four : InteriorFourFamily M A T d)
    (shared : ∀ u ∈ closedBall (0:Labels) d, ∀ v : ℕ → Labels, (∀ n, v n ∈ closedBall (0:Labels) d) →
      SharedPatches (M u) (correctionOrbit T ∘ v)) : InteriorFiveFamily M T d := by
  intro b act a ha
  let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
  let W := b.background M A
  have h : InteriorFour X a := (four b act a ha).1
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
  refine h.upgrade eq (fun i p S hk hs j => ((tan b act).2 _ (hu i) p S hk hs j).1) ?_
  intro v x hx z hz
  let w := fun n => (v n).1.val
  have cw (n) : AllFrames (correctionOrbit T (w n)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pt⟩ := data.sol _ (m (v n))
    exact fun F => pt.convergence F
  exact shared_cluster (w:=correctionOrbit T ∘ w) (s:=b) (shared _ (m (v 0)) w (fun n => m (v n))) cw hx hz
    (fun n _ hy => (h.smooth (v n)).smooth.contDiffAt (isOpen_ball.mem_nhds hy))

open scoped Matrix.Norms.Operator
theorem interior_five_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
    interior_four_family hc hC
  obtain ⟨ε,ep,get⟩ := shared_threshold K
  refine ⟨d,min r ε,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,lt_min rp ep,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,spatial,cm,tm,four,obs,joint,sol,coord⟩ := fam R ⟨hr.1,(lt_min_iff.mp hr.2).1⟩ p band
  let U := closedBall (0:Labels) (d/4)
  have sub : U ⊆ ball (0:Labels) d := closedBall_subset_ball (by linarith)
  have shared := get (S:=U) (T:=T) (M:=M) R ⟨hr.1,(lt_min_iff.mp hr.2).2⟩ (p:=p) (s:=s)
    (H:=H) (θ:=θ) (J:=J) (B:=B) (Z:=Z) (D:=D) (W:=W) (Y:=Y) (N:=N)
    hl atlas (fun u hu => (sol u (sub hu)).2.2)
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    tan,coupled,sob,spatial,cm,tm,four,data.interior_five (by positivity) tan four shared,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking


