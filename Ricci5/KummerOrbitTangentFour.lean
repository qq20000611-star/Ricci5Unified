import Ricci5.KummerOrbitTangentChain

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
local instance instTangentFourTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {a d : ℝ} {W X : Labels × C2 → ChartTriple}

theorem background_four (sw : ∀ u ∈ closedBall (0:Labels) a, ∀ x, ContDiffAt ℝ ∞ W (u,x)) :
    InteriorFour W a := by
  let U := fun i : JointDirections a => i.1.val
  let V := fun i : JointDirections a => i.2.val
  have cu : Continuous U := by unfold U; fun_prop
  have cv : Continuous V := by unfold V; fun_prop
  obtain ⟨w,v⟩ := background_slice_jets (W:=W) cu cv (fun i => sw _ i.1.property)
  have s (i : JointDirections a) : SmoothSlice W (U i) := SmoothSlice.of_smooth (sw _ i.1.property)
  have h (i) := (s i).first (V i)
  exact ⟨s,w,(v.sup h).mass (fun i _ hx => (h i).contDiffAt (isOpen_ball.mem_nhds hx))⟩

theorem correction_four (ha : a < d/2) (hd : 0 < d)
    (e : ∀ u ∈ ball (0:Labels) (d/2), SpatialEquation W X u)
    (s : ∀ u ∈ ball (0:Labels) (d/2), SmoothSlice X u)
    (weak : ∀ u ∈ ball (0:Labels) (d/2), ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun x => fderiv ℝ X (u,x) (p,0) j))
    (jets : ∀ k ≤ 3, ContinuousOn (fun z : Labels × C2 =>
      iteratedFDeriv ℝ k (fun y => X (z.1,y)) z.2) (closedBall (0:Labels) d ×ˢ modeBall))
    (base : UniformMass (fun i : JointDirections a => familyTangent X i) 0) :
    InteriorFour X a := by
  let U := fun i : JointDirections a => i.1.val
  let V := fun i : JointDirections a => i.2.val
  have cu : Continuous U := by unfold U; fun_prop
  have cv : Continuous V := by unfold V; fun_prop
  have sub (i : JointDirections a) : U i ∈ ball (0:Labels) (d/2) := closedBall_subset_ball ha i.1.property
  have sm := fun i => s _ (sub i)
  have j := SliceJets.param (B:=fun u y => X (u,y)) cu
    (fun i => closedBall_subset_closedBall (by linarith : a ≤ d) i.1.property)
    (fun i => (sm i).smooth) jets
  exact ⟨sm,j,tangent_interior (W:=W) (X:=X) cu cv (fun i => e _ (sub i))
    sm (fun i => weak _ (sub i)) j base⟩

def InteriorFourFamily (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    let F := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    ∀ a < d/2, InteriorFour X a ∧ InteriorFour F a ∧
      ∀ p q : C2, InteriorFour (fun z => tripleMetric (F z) p q) a


theorem VariationData.interior_four {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {P : BackgroundScale}
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (tan : TangentSystem M A T d) (smooth : SpatiallySmoothFamily M A T d)
    (mass : TangentMassFamily M A T d)
    (jets : ∀ b : ModeSite, ∀ i : ℕ, i ≤ 3 → ContinuousOn (fun z : Labels × C2 =>
      iteratedFDeriv ℝ i (b.correction (correctionOrbit T z.1)) z.2)
        (closedBall (0:Labels) d ×ˢ modeBall)) : InteriorFourFamily M A T d := by
  intro b act X F a ha
  let W := b.background M A
  have sub : ball (0:Labels) (d/2) ⊆ closedBall (0:Labels) d :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have sw (u) (hu : u ∈ ball (0:Labels) (d/2)) (x : C2) : ContDiffAt ℝ ∞ W (u,x) :=
    (data.joint u (sub hu) b.i b.o b.r b.t x).2
  have eq (u) (hu : u ∈ ball (0:Labels) (d/2)) : SpatialEquation W X u := by
    obtain ⟨_,site,_⟩ := data.cubic b act
    obtain ⟨_,_,_,_,_,_,_,h,det,hn,pos,sm,sol⟩ := data.sol u (sub hu)
    exact ⟨sw u hu,site.regular u (sub hu),(smooth b act u hu).1.diff,
      fun x hx j => (sol.site_closed b hx j).1.2,
      fun x hx => sol.coupled_negative h det hn pos sm b (act u (sub hu)) hx,
      fun x hx v => ((tan b act).1 (u,x) ⟨hu,hx⟩ v).1⟩
  have h : InteriorFour X a := correction_four (X:=X) ha hd eq
    (fun u hu => (smooth b act u hu).1)
    (fun u hu p S hk hs j => ((tan b act).2 u hu p S hk hs j).1)
    (jets b) (mass b act a ha).1
  have w : InteriorFour W a := background_four (W:=W)
    (fun u hu => sw u (closedBall_subset_ball ha hu))
  have f : InteriorFour F a := w.add h
  refine ⟨h,f,?_⟩
  intro p q
  have unit (i : JointDirections a) (x) (hx : x ∈ modeBall) :
      ∀ᶠ z in 𝓝 (i.1.val,x), UnitWedge (F z) := by
    have m : (i.1.val,x) ∈ ball (0:Labels) (d/2) ×ˢ modeBall :=
      ⟨closedBall_subset_ball ha i.1.property,hx⟩
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds m] with z hz
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pt⟩ := data.sol _ (sub hz.1)
    exact unitWedge_of_gram b.i (pt.local_gram b.i b.o b.hr b.ht (act _ (sub hz.1) hz.2))
  apply f.post (g:=fun Z => canonicalMetric Z p q)
    (fun i x hx => (unit i x hx).self_of_nhds.definite.metric_smooth p q)
  intro i x hx
  filter_upwards [unit i x hx] with z hz
  exact congrArg (fun m => m p q) hz.canonical_eq.symm

theorem InteriorFour.bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Labels × C2 → E} (h : InteriorFour B a) :
    UniformMass (fun i : closedBall (0:Labels) a => fun x => B (i.val,x)) 4 ∧
    UniformMass (fun i : JointDirections a => familyTangent B i) 3 :=
  ⟨h.four,h.tangent⟩

open scoped Matrix.Norms.Operator

theorem interior_four_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
    uniform_interior_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,spatial,cm,tm,obs,joint,sol,coord⟩ := fam R hr p band
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    tan,coupled,sob,spatial,cm,tm,data.interior_four (by positivity) tan spatial tm jets,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking


