import Ricci5.KummerOrbitRoughBootstrap
import Ricci5.KummerOrbitRoughComposition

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


set_option synthInstance.maxHeartbeats 160000
local instance instRoughSliceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {W X : Labels × C2 → ChartTriple} {u : Labels}

theorem SpatialEquation.first_smooth (a : SpatialEquation W X u)
    (c : ∀ v : Labels × C2, ContinuousOn (fun x => fderiv ℝ X (u,x) v) modeBall)
    (weak : ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun y => fderiv ℝ X (u,y) (p,0) j)) : SmoothSlice X u := by
  refine ⟨a.df,a.smooth,?_⟩
  rintro ⟨p,v⟩
  apply smooth_of_all_orders (c (p,v))
  intro o ρ sub n
  have h := a.all_orders sub (n+1)
  have par := a.gain sub h (p,0) (weak p)
  have sp := a.gain sub h (0,v) (fun _ hk hs => spatial_weak_patch a.sm a.df a.cl hk hs v)
  have e : (fun x => fderiv ℝ X (u,x) (p,v)) = (fun x => fderiv ℝ X (u,x) (p,0)) +
      (fun x => fderiv ℝ X (u,x) (0,v)) := by
    funext x
    rw [Pi.add_apply,←map_add]
    simp
  rw [e]
  intro r hr L
  obtain ⟨f,hf,cf,ef⟩ := par.add sp r hr L
  exact ⟨f,hf.previous,cf,ef⟩

theorem smoothSlice_metric (a : SmoothSlice X u)
    (unit : ∀ x ∈ modeBall, ∀ᶠ z in 𝓝 (u,x), UnitWedge (X z)) (p q : C2) :
    SmoothSlice (fun z => tripleMetric (X z) p q) u := by
  let g := fun Z => canonicalMetric Z p q
  have sm (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ g (X (u,x)) :=
    (unit x hx).self_of_nhds.definite.metric_smooth p q
  apply (a.post sm).congr
  intro x hx
  filter_upwards [unit x hx] with z hz
  exact congrArg (fun m => m p q) hz.canonical_eq.symm

def SpatiallySmoothFamily (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    let F := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    ∀ u ∈ ball (0:Labels) (d/2), SmoothSlice X u ∧ SmoothSlice F u ∧
      ∀ p q : C2, SmoothSlice (fun z => tripleMetric (F z) p q) u

theorem VariationData.spatially_smooth {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ} {P : BackgroundScale}
    (a : VariationData M A T P (closedBall 0 d)) (dp : 0 < d) (joint : JointCOne M A T d)
    (tan : TangentSystem M A T d) : SpatiallySmoothFamily M A T d := by
  intro b act X F u hu
  let W := b.background M A
  let U := ball (0:Labels) (d/2) ×ˢ modeBall
  have op : IsOpen U := isOpen_ball.prod isOpen_ball
  have inc : ball (0:Labels) (d/2) ⊆ closedBall (0:Labels) d :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have m := inc hu
  obtain ⟨_,site,_⟩ := a.cubic b act
  obtain ⟨_,_,_,_,_,_,_,h,det,hn,ha,sm,sol⟩ := a.sol u m
  have sw (x : C2) : ContDiffAt ℝ ∞ W (u,x) := (a.joint u m b.i b.o b.r b.t x).2
  have cx (x) (hx : x ∈ modeBall) : ContDiffAt ℝ 1 X (u,x) :=
    (joint b act).1.contDiffAt (op.mem_nhds (show (u,x) ∈ U from ⟨hu,hx⟩))
  have eq : SpatialEquation W X u := ⟨sw,site.regular u m,
    fun x hx => (cx x hx).differentiableAt one_ne_zero,
    fun x hx j => (sol.site_closed b hx j).1.2,
    fun x hx => sol.coupled_negative h det hn ha sm b (act u m) hx,
    fun x hx v => ((tan b act).1 (u,x) ⟨hu,hx⟩ v).1⟩
  have c (v : Labels × C2) : ContinuousOn (fun x => fderiv ℝ X (u,x) v) modeBall := by
    intro x hx
    have t := ((cx x hx).fderiv_right (m:=0) (by simp)).continuousAt
    exact ((t.comp (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply
      (continuousAt_const (y:=v))).continuousWithinAt
  have sx := eq.first_smooth c (fun p S hk hs j => ((tan b act).2 u hu p S hk hs j).1)
  have sf : SmoothSlice F u := (SmoothSlice.of_smooth sw).add sx
  refine ⟨sx,sf,smoothSlice_metric sf ?_⟩
  intro x hx
  filter_upwards [op.mem_nhds (show (u,x) ∈ U from ⟨hu,hx⟩)] with z hz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pt⟩ := a.sol _ (inc hz.1)
  exact unitWedge_of_gram b.i (pt.local_gram b.i b.o b.hr b.ht (act _ (inc hz.1) hz.2))

open scoped Matrix.Norms.Operator
theorem spatially_smooth_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
    sobolev_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,obs,joint,sol,coord⟩ := fam R hr p band
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    tan,coupled,sob,data.spatially_smooth (by positivity) cOne tan,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking


