import Ricci5.KummerOrbitTangentTransport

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


local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem balanceVariation_gram {W X V Y : ChartTriple}
    (h : ∀ j, balanceVariation j W X V Y = 0) (j k : Fin 3) :
    crossRow j (V+Y) (W+X) k + crossRow k (V+Y) (W+X) j = 0 := by
  have a := congrFun (h j) k
  have b := congrFun (h k) j
  have c (U Z : ChartTriple) (i l : Fin 3) : crossRow i U Z l = crossRow l Z U i :=
    cross_commute _ _
  simp only [balanceVariation,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at a b
  simp only [map_add,_root_.add_apply,Pi.add_apply]
  rw [c X V,c W V,c X Y] at a b
  linarith only [a,b]

theorem weak_patch_parameter {F : Labels × C2 → ChartTriple}
    {U : Set Labels} {u : Labels} (hu : U ∈ 𝓝 u) {S : Set C2} (hk : IsCompact S)
    (h : ∀ z ∈ U ×ˢ S, ContDiffAt ℝ 1 F z)
    (j : Fin 3) (cl : ∀ v ∈ U, ∀ x ∈ S, Mode.ClosedTwoAt (fun y => F (v,y) j) x)
    (p : Labels) :
    WeakPatch S (fun x => fderiv ℝ F (u,x) (p,0) j) := by
  refine ⟨?_,distribution_closed_parameter hu hk h j cl p⟩
  have ct : ContinuousOn (fun x => fderiv ℝ F (u,x) (p,0) j) S := by
    intro x hx
    have a := (h (u,x) ⟨mem_of_mem_nhds hu,hx⟩).fderiv_right (m:=0) (by simp)
    have b : ContinuousAt (fun y : C2 => fderiv ℝ F (u,y) (p,0)) x :=
      (a.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply continuousAt_const
    exact ((continuous_apply j).continuousAt.comp b).continuousWithinAt
  apply (memLp_two_iff_integrable_sq_norm (ct.aestronglyMeasurable hk.measurableSet)).mpr
  exact (ct.norm.pow 2).integrableOn_compact hk

def TangentSystem (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let W := b.background M A
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    let F := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    (∀ z ∈ ball (0:Labels) (d/2) ×ˢ modeBall, ∀ v : Labels × C2,
      (∀ j, balanceVariation j (W z) (X z) (fderiv ℝ W z v) (fderiv ℝ X z v) = 0) ∧
      ∀ j k, crossRow j (fderiv ℝ F z v) (F z) k + crossRow k (fderiv ℝ F z v) (F z) j = 0) ∧
    ∀ u ∈ ball (0:Labels) (d/2), ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j : Fin 3, WeakPatch S (fun x => fderiv ℝ X (u,x) (p,0) j) ∧
        WeakPatch S (fun x => fderiv ℝ F (u,x) (p,0) j)

theorem VariationData.tangent_system {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ} {P : BackgroundScale}
    (a : VariationData M A T P (closedBall 0 d)) (dp : 0 < d) (joint : JointCOne M A T d) :
    TangentSystem M A T d := by
  intro b act W X F
  let U := ball (0:Labels) (d/2)
  have sub : U ⊆ closedBall (0:Labels) d :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have op : IsOpen (U ×ˢ modeBall) := isOpen_ball.prod isOpen_ball
  obtain ⟨cx,cf,_⟩ := joint b act
  constructor
  · intro z hz v
    have dw : DifferentiableAt ℝ W z :=
      (a.joint _ (sub hz.1) b.i b.o b.r b.t z.2).2.differentiableAt (by simp)
    have dx : DifferentiableAt ℝ X z :=
      (cx.contDiffAt (op.mem_nhds hz)).differentiableAt one_ne_zero
    have eq (j) : balanceVariation j (W z) (X z) (fderiv ℝ W z v) (fderiv ℝ X z v) = 0 := by
      let C : Period := fun k => (1:Mat) j k * Complex.normSq b.i.areaCoefficient
      have g : (fun y => balanceRow j (W y) (X y)) =ᶠ[𝓝 z] (fun _ => C) := by
        filter_upwards [op.mem_nhds hz] with y hy
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sol⟩ := a.sol _ (sub hy.1)
        exact sol.balance_row b (act _ (sub hy.1)) hy.2 j
      rw [←balanceRow_fderiv dw dx,g.fderiv_eq,fderiv_const_apply]
      rfl
    refine ⟨eq,?_⟩
    have df : fderiv ℝ F z = fderiv ℝ W z + fderiv ℝ X z :=
      (dw.hasFDerivAt.add dx.hasFDerivAt).fderiv
    rw [df]
    exact balanceVariation_gram eq
  · intro u hu p S hk hs j
    have cl (v) (hv : v ∈ U) (x) (hx : x ∈ S) :
        Mode.ClosedTwoAt (fun y => X (v,y) j) x ∧ Mode.ClosedTwoAt (fun y => F (v,y) j) x := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sol⟩ := a.sol _ (sub hv)
      exact sol.site_closed b (hs hx) j
    exact ⟨weak_patch_parameter (F:=X) (isOpen_ball.mem_nhds hu) hk
      (fun z hz => cx.contDiffAt (op.mem_nhds ⟨hz.1,hs hz.2⟩)) j (fun v hv x hx => (cl v hv x hx).1) p,
      weak_patch_parameter (F:=F) (isOpen_ball.mem_nhds hu) hk
      (fun z hz => cf.contDiffAt (op.mem_nhds ⟨hz.1,hs hz.2⟩)) j (fun v hv x hx => (cl v hv x hx).2) p⟩

open scoped Matrix.Norms.Operator
theorem tangent_system_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
    joint_cOne_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,obs,joint,sol,coord⟩ := fam R hr p band
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    data.tangent_system (by positivity) cOne,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking
