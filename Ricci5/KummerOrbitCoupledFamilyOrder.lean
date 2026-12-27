import Ricci5.KummerOrbitCoupledFourth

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
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {o : C2} {ρ : ℝ} {W X : Labels × C2 → ChartTriple} {u : Labels}

def SpatialOrders (X : Labels × C2 → ChartTriple) (u : Labels) (o : C2) (ρ : ℝ) :=
  TripleOrder 4 o ρ (fun x => X (u,x)) ∧
  ∀ v : Labels × C2, TripleOrder 3 o ρ (fun x => fderiv ℝ X (u,x) v)

theorem tripleOrder_regular {n : ℕ} {Y : C2 → ChartTriple}
    (h : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ n Y x) : TripleOrder n o ρ Y := by
  intro r hr L
  exact local_chart_order (fun x hx => L.contDiff.contDiffAt.comp x (h x hx)) hr

theorem SpatialOrders.add_background (h : SpatialOrders X u o ρ)
    (sm : ∀ x : C2, ContDiffAt ℝ ∞ W (u,x))
    (df : ∀ x ∈ modeBall, DifferentiableAt ℝ X (u,x)) (sub : closedBall o ρ ⊆ modeBall) :
    SpatialOrders (W+X) u o ρ := by
  have incl (n : ℕ) (x : C2) : ContDiffAt ℝ n (fun y : C2 => (u,y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have reg : TripleOrder 4 o ρ (fun y => W (u,y)) := tripleOrder_regular fun x _ =>
    ((sm x).of_le (by simp)).comp x (incl 4 x)
  refine ⟨reg.add h.1,?_⟩
  intro v
  have dr : TripleOrder 3 o ρ (fun y => fderiv ℝ W (u,y) v) := tripleOrder_regular fun x _ =>
    (((sm x).fderiv_right (m:=3) (by simp)).comp x (incl 3 x)).clm_apply contDiffAt_const
  intro r hr L
  obtain ⟨f,hf,cf,ef⟩ := dr.add (h.2 v) r hr L
  refine ⟨f,hf,cf,?_⟩
  intro x hx
  have a := (sm x).differentiableAt (by simp)
  have b := df x (sub (closedBall_subset_closedBall hr.2.le hx))
  exact (ef hx).trans (congrArg L (DFunLike.congr_fun (a.hasFDerivAt.add b.hasFDerivAt).fderiv v).symm)

theorem spatial_orders_of_tangent
    (sub : closedBall o ρ ⊆ modeBall)
    (sm : ∀ x ∈ modeBall, ContDiffAt ℝ 3 (fun y => X (u,y)) x)
    (df : ∀ x ∈ modeBall, DifferentiableAt ℝ X (u,x))
    (cl : ∀ x ∈ modeBall, ∀ j, extDeriv (fun y => X (u,y) j) x = 0)
    (sw : ∀ x : C2, ContDiffAt ℝ ∞ W (u,x))
    (neg : ∀ x ∈ modeBall, coupledNegative (coupledSymbol (W (u,x)) (X (u,x))))
    (eq : ∀ x ∈ modeBall, ∀ v : Labels × C2, ∀ j,
      balanceVariation j (W (u,x)) (X (u,x)) (fderiv ℝ W (u,x) v) (fderiv ℝ X (u,x) v) = 0)
    (pr : ∀ p : Labels, TripleOrder 3 o ρ (fun x => fderiv ℝ X (u,x) (p,0))) :
    SpatialOrders X u o ρ := by
  have incl (x : C2) : ContDiffAt ℝ 3 (fun y : C2 => (u,y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have w (x : C2) : ContDiffAt ℝ 3 (fun y => W (u,y)) x :=
    ((sw x).of_le (by simp)).comp x (incl x)
  have sp (v : C2) : TripleOrder 3 o ρ (fun x => fderiv ℝ X (u,x) (0,v)) := by
    apply CoupledPatch.order (P:=fun x => coupledSymbol (W (u,x)) (X (u,x)))
    refine ⟨spatial_weak_patch sm df cl (isCompact_closedBall _ _) sub v,?_,
      fun x hx => neg x (sub hx),?_⟩
    · intro x hx
      have t := ((coupledSymbol_smooth.of_le (m:=3) (by simp)).contDiffAt
        (x:=(W (u,x),X (u,x)))).comp x ((w x).prodMk (sm x (sub hx)))
      exact t
    · intro x hx
      have cv : ContDiffAt ℝ 3 (fun y => fderiv ℝ W (u,y) (0,v)) x :=
        (((sw x).fderiv_right (m:=3) (by simp)).comp x (incl x)).clm_apply contDiffAt_const
      apply coupled_source (Y:=fun y => fderiv ℝ X (u,y) (0,v)) (w x) (sm x (sub hx)) cv
      filter_upwards [isOpen_ball.mem_nhds (sub hx)] with z hz using eq z hz (0,v)
  refine ⟨triple_fourth (fun x hx => sm x (sub hx)) ?_,?_⟩
  · intro v r hr L
    obtain ⟨f,hf,cf,ef⟩ := sp v r hr L
    refine ⟨f,hf,cf,?_⟩
    intro x hx
    have g : HasFDerivAt (fun y => (u,y)) (ContinuousLinearMap.inr ℝ Labels C2) x :=
      (hasFDerivAt_const u x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
    have h := (df x (sub (closedBall_subset_closedBall hr.2.le hx))).hasFDerivAt.comp x g
    exact (ef hx).trans (congrArg L (DFunLike.congr_fun h.fderiv v).symm)
  · rintro ⟨p,v⟩
    have e : (fun x => fderiv ℝ X (u,x) (p,v)) = (fun x => fderiv ℝ X (u,x) (p,0)) +
        (fun x => fderiv ℝ X (u,x) (0,v)) := by
      funext x
      rw [Pi.add_apply,←map_add]
      simp
    rw [e]
    exact (pr p).add (sp v)


def SobolevFamily (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    let F := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    ∀ u ∈ ball (0:Labels) (d/2), ∀ o : C2, ∀ ρ : ℝ, closedBall o ρ ⊆ modeBall →
      SpatialOrders X u o ρ ∧ SpatialOrders F u o ρ

theorem VariationData.sobolev_family {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ} {P : BackgroundScale}
    (a : VariationData M A T P (closedBall 0 d)) (dp : 0 < d) (joint : JointCOne M A T d)
    (tan : TangentSystem M A T d) (coupled : CoupledFamily M A T d) :
    SobolevFamily M A T d := by
  intro b act X F u hu o ρ sub
  let W := b.background M A
  have inc : ball (0:Labels) (d/2) ⊆ closedBall (0:Labels) d :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have m := inc hu
  obtain ⟨_,site,_⟩ := a.cubic b act
  obtain ⟨_,_,_,_,_,_,_,h,det,hn,ha,sm,sol⟩ := a.sol u m
  have sw (x : C2) : ContDiffAt ℝ ∞ W (u,x) := (a.joint u m b.i b.o b.r b.t x).2
  have df (x) (hx : x ∈ modeBall) : DifferentiableAt ℝ X (u,x) :=
    ((joint b act).1.contDiffAt (x:=(u,x)) ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show (u,x) ∈ ball (0:Labels) (d/2) ×ˢ modeBall from ⟨hu,hx⟩))).differentiableAt one_ne_zero
  have sx : SpatialOrders X u o ρ := spatial_orders_of_tangent sub (site.regular u m) df
    (fun x hx j => (sol.site_closed b hx j).1.2) sw
    (fun x hx => sol.coupled_negative h det hn ha sm b (act u m) hx)
    (fun x hx v => ((tan b act).1 (u,x) ⟨hu,hx⟩ v).1)
    (fun p => (coupled b act u hu p _ (isCompact_closedBall o ρ) sub).order)
  exact ⟨sx,sx.add_background sw df sub⟩

open scoped Matrix.Norms.Operator
theorem sobolev_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
    coupled_patch_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,obs,joint,sol,coord⟩ := fam R hr p band
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    tan,coupled,data.sobolev_family (by positivity) cOne tan coupled,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking

