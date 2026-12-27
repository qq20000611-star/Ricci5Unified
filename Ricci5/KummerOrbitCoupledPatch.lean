import Ricci5.KummerOrbitCoupledCut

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

structure CoupledPatch (S : Set C2) (P : C2 → CoupledRows) (Y : C2 → ChartTriple) : Prop where
  weak : ∀ j, WeakPatch S (fun x => Y x j)
  regular : ∀ x ∈ S, ContDiffAt ℝ 3 P x
  negative : ∀ x ∈ S, coupledNegative (P x)
  source : ∀ x ∈ S, ContDiffAt ℝ 3 (fun z => P z (Y z)) x

theorem coupledSymbol_smooth :
    ContDiff ℝ ∞ (fun z : ChartTriple × ChartTriple => coupledSymbol z.1 z.2) := by
  let _ := two_finite
  apply contDiff_clm_apply_iff.mpr
  intro Y
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ∞ (fun z : ChartTriple × ChartTriple =>
    crossRow j Y z.1 + (2:ℝ)⁻¹ • (crossRow j Y z.2 + (crossRow j).flip Y z.2))
  exact ((crossRow j Y).contDiff.comp contDiff_fst).add
    ((((crossRow j Y).contDiff.comp contDiff_snd).add
      (((crossRow j).flip Y).contDiff.comp contDiff_snd)).const_smul _)

theorem coupled_source {W X V Y : C2 → ChartTriple} {x : C2}
    (w : ContDiffAt ℝ 3 W x) (a : ContDiffAt ℝ 3 X x) (v : ContDiffAt ℝ 3 V x)
    (eq : ∀ᶠ z in 𝓝 x, ∀ i, balanceVariation i (W z) (X z) (V z) (Y z) = 0) :
    ContDiffAt ℝ 3 (fun z => coupledSymbol (W z) (X z) (Y z)) x := by
  apply contDiffAt_pi.mpr
  intro j
  have c : ContDiffAt ℝ 3 (fun z => -(crossRow j (X z) (V z) + (2:ℝ)⁻¹ •
      (crossRow j (V z) (W z) + crossRow j (W z) (V z)))) x :=
    ((((crossRow j).contDiff.contDiffAt.comp x a).clm_apply v).add
      (((((crossRow j).contDiff.contDiffAt.comp x v).clm_apply w).add
        (((crossRow j).contDiff.contDiffAt.comp x w).clm_apply v)).const_smul _)).neg
  apply c.congr_of_eventuallyEq
  filter_upwards [eq] with z hz
  apply eq_neg_of_add_eq_zero_left
  rw [coupledSymbol_apply,←hz j]
  simp only [balanceVariation,map_zero,_root_.zero_apply,add_zero,zero_add,smul_add]
  abel


def CoupledFamily (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let W := b.background M A
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    ∀ u ∈ ball (0:Labels) (d/2), ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      CoupledPatch S (fun x => coupledSymbol (W (u,x)) (X (u,x)))
        (fun x => fderiv ℝ X (u,x) (p,0))

theorem VariationData.coupled_family {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ} {P : BackgroundScale}
    (a : VariationData M A T P (closedBall 0 d)) (dp : 0 < d) (tan : TangentSystem M A T d) :
    CoupledFamily M A T d := by
  intro b act W X u hu p S hk hs
  have sub : ball (0:Labels) (d/2) ⊆ closedBall (0:Labels) d :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have m := sub hu
  obtain ⟨_,site,_⟩ := a.cubic b act
  obtain ⟨_,_,_,_,_,_,_,h,det,hn,ha,sm,sol⟩ := a.sol u m
  have sx (x) (hx : x ∈ modeBall) : ContDiffAt ℝ 3 (fun y => X (u,y)) x :=
    site.regular u m x hx
  have sw (x : C2) : ContDiffAt ℝ ∞ W (u,x) := (a.joint u m b.i b.o b.r b.t x).2
  have incl (x : C2) : ContDiffAt ℝ 3 (fun y : C2 => (u,y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have w (x : C2) : ContDiffAt ℝ 3 (fun y => W (u,y)) x :=
    ((sw x).of_le (by simp)).comp x (incl x)
  refine ⟨fun j => ((tan b act).2 u hu p S hk hs j).1,?_,
    fun x hx => sol.coupled_negative h det hn ha sm b (act u m) (hs hx),?_⟩
  · intro x hx
    have t := ((coupledSymbol_smooth.of_le (m:=3) (by simp)).contDiffAt (x:=(W (u,x),X (u,x)))).comp x ((w x).prodMk (sx x (hs hx)))
    exact t
  · intro x hx
    have cv : ContDiffAt ℝ 3 (fun y => fderiv ℝ W (u,y) (p,0)) x :=
      (((sw x).fderiv_right (m:=3) (by simp)).comp x (incl x)).clm_apply contDiffAt_const
    apply coupled_source (Y:=fun y => fderiv ℝ X (u,y) (p,0)) (w x) (sx x (hs hx)) cv
    filter_upwards [isOpen_ball.mem_nhds (hs hx)] with z hz
    exact ((tan b act).1 (u,z) ⟨hu,hz⟩ (p,0)).1

theorem CoupledPatch.cut_bound {P : C2 → CoupledRows} {Y : C2 → ChartTriple}
    {o : C2} {r R : ℝ} (a : CoupledPatch (closedBall o R) P Y) (hr : 0 < r) (lt : r < R) :
    ∃ H : ℝ, 0 < H ∧ ∀ (B : C2 → ChartTriple), ContDiff ℝ ∞ B →
      (∀ x ∈ closedBall o R, ∀ i, extDeriv (fun z => B z i) x = 0) →
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ f : C2 → ℝ, Integrable f windowHaar →
      (∀ x, 0 ≤ f x) → (∀ x ∈ closedBall o R, tripleCost P B v x ≤ f x) →
      ∀ j : Fin 3, (∫ x in closedBall o r, ‖fderiv ℝ (fun z => B z j) x v‖^2 ∂windowHaar) ≤
          H * ∫ x, f x ∂windowHaar := by
  have ct : ContinuousOn (tripleJet P) (closedBall o R) := fun x hx =>
    ((a.regular x hx).continuousAt.prodMk_nhds
      ((a.regular x hx).fderiv_right (m:=1) (by norm_num)).continuousAt).mono_left nhdsWithin_le_nhds
  have kn : ∀ z ∈ tripleJet P '' closedBall o R, coupledNegative z.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact a.negative x hx
  obtain ⟨H,hp,get⟩ := coupled_caccioppoli ((isCompact_closedBall _ _).image_of_continuousOn ct) kn o hr lt
  exact ⟨H,hp,get P (mapsTo_image _ _) (fun x hx => (a.regular x hx).differentiableAt (by norm_num))⟩

open scoped Matrix.Norms.Operator
theorem coupled_patch_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
    tangent_system_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,obs,joint,sol,coord⟩ := fam R hr p band
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    tan,data.coupled_family (by positivity) tan,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking
