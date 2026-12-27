import Ricci5.KummerOrbitMetricRate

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
local instance instWeightedMetricFirstTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator



def FirstMetricCover (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (u : Labels) (R θ : ℝ) (L H K N : ℕ → ℝ) : Prop :=
  (M u).ScaleCover (R^8) θ fun y i o r t =>
    let W := fun z : Labels × C2 => (M z.1).approximateTriple (A z.1) i o r t z.2
    let X := fun z : Labels × C2 => patchLimit i o r t (correctionOrbit T z.1) z.2
    let g := metricDifferenceAt W X
    WeightedSpatialOrders (fun x => X (u,x)) L (R^8) y ∧
    WeightedSpatialOrders (fun x => g (u,x)) H (R^8) y ∧
    ∀ v : Labels, ‖v‖ ≤ 1 →
      WeightedSpatialOrders (fun x => fderiv ℝ X (u,x) (v,0)) K (R^8) y ∧
      WeightedSpatialOrders (fun x => fderiv ℝ g (u,x) (v,0)) N (R^8) y

theorem weighted_metric_first_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ U : ℝ, ∃ S G E F J₁ J₂ J₃ L₀ H₀ : ℕ → ℝ,
    (∀ n, 0 ≤ J₃ n) ∧ (∀ n, 0 ≤ L₀ n) ∧ (∀ n, 0 ≤ H₀ n) ∧ (∀ n, 0 ≤ J₂ n) ∧ 0 ≤ U ∧ (∀ n, 0 ≤ J₁ n) ∧ (∀ n, 0 ≤ E n) ∧ (∀ n, 0 ≤ F n) ∧ (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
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
      (∀ u ∈ ball (0:Labels) (min (d/8) (c/4)),
        FirstMetricCover M (fun w => normalizer (R^8) (p+w)) T u R θ L₀ H₀ J₂ J₃) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E,F,J₁,up,j₁,pe,pf,
    gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ := weighted_variation_family hc hC
  let m := relativeFloor c
  have mp := relativeFloor_pos hc
  have vp : 0 < shiftFactor c C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε,τ,ep,τp,L₀,H₀,J₂,J₃,l₀,h₀,j₂,j₃,all⟩ := first_metric_orders mp vp up
    (show 0 < c/4 by positivity) (2*(C+c/4)) B J₁
  obtain ⟨ρ,pp,small⟩ := gain_small B 1 ep
  have kl : 0 < coreRadius := coreRadius_pos
  refine ⟨d,min r (min τ (min ρ (min coreRadius m))),K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E,F,J₁,J₂,J₃,L₀,H₀,
    j₃,l₀,h₀,j₂,up,j₁,pe,pf,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,
    lt_min rp (lt_min τp (lt_min pp (lt_min kl mp))),hk,hl,?_⟩
  intro R hr p band
  obtain ⟨rr,rest⟩ := lt_min_iff.mp hr.2
  obtain ⟨rt,rest'⟩ := lt_min_iff.mp rest
  obtain ⟨rs,more⟩ := lt_min_iff.mp rest'
  obtain ⟨rc,rm⟩ := lt_min_iff.mp more
  have ha := pow_pos hr.1 8
  have ra : R^8 ≤ R := pow_le_of_le_one hr.1.le (rc.le.trans core_le_one) (by decide)
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,var,coord⟩ := fam R ⟨hr.1,rr⟩ p band
  refine ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,var,?_,coord⟩
  intro u hu
  obtain ⟨ud,uc⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hu)
  have uh : u ∈ ball (0:Labels) d := mem_ball_zero_iff.mpr (by linarith)
  have mid : u ∈ ball (0:Labels) (d/4/2) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨_,h,det,hn,_,_,_,_,_,point,_,spat,_⟩ := (sol u uh).2.2
  have strip := relative_scale_band hc hr.1 band uc.le h
  have info : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
      ∀ b, magnitude ((p+w) b) ∈ Icc (c/4) (2*(C+c/4)) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    obtain ⟨a,b⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hw)
    exact ⟨(sol w (mem_ball_zero_iff.mpr (by linarith))).2.2.2.1,relative_magnitude_strip band b.le⟩
  let A := fun w => normalizer (R^8) (p+w)
  have model : JointModel M A u := (joint u (mem_ball_zero_iff.mpr (by linarith))).2.1
  have rp := hr.1
  intro y
  obtain ⟨i,inst,o,l,t,eq,pr,pt,dom,geom,reg⟩ := spat y
  refine ⟨i,inst,o,l,t,eq,pr,pt,dom,geom,?_⟩
  let b : ScaleChart m (shiftFactor c C) := ⟨M u,relativePeriod (R^8) p u,s,A u,h,det,hn,R^8,pow_pos rp 8,strip,y,i,inst,o,l,t,eq,pr,pt,dom,by
    clear reg
    cases i with
    | cap => exact geom
    | window => exact ⟨geom.1,geom.2.2⟩⟩
  have wide : b.width (min θ (1/64)) := by
    change min θ (1/64)^4 * radiusAt (R^8) y ^ 4 ≤ (l*t)^2
    have pos : 0 ≤ min θ (1/64) := le_min tp.le (by norm_num)
    clear reg
    cases i with
    | cap =>
      obtain ⟨_,_,_,h₁,h₂⟩ := geom
      rw [h₁,h₂]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos (min_le_right _ _) 4)
        (pow_nonneg (le_trans (pow_pos rp 8).le (radius_lower (pow_pos rp 8) y)) 4)).trans_eq (by ring)
    | window =>
      obtain ⟨_,h₁,h₂⟩ := geom
      rw [h₂,h₁]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos (min_le_left _ _) 4)
        (pow_nonneg (le_trans (pow_pos rp 8).le (radius_lower (pow_pos rp 8) y)) 4)).trans_eq (by ring)
  have act : ∀ v ∈ closedBall (0:Labels) (d/4), b.site.active (M v) := by
    intro v _
    have inner : modeBall ⊆ (M u).zoomDomain i o l t := b.active
    change modeBall ⊆ (M v).zoomDomain i o l t
    unfold zoomDomain activeChart at inner ⊢
    rwa [atlas v,←atlas u]
  have sm (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (b.site.correction (correctionOrbit T u)) x := by
    have c := (smooth b.site act).1.contDiffAt ((spatialDomain_open _).mem_nhds
      (show (u,x) ∈ spatialDomain (d/4/2) from ⟨mid,hx⟩))
    exact c.comp (f:=fun y => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  rw [tripleDifference_eq,mul_div_assoc] at reg
  have low : SpatialBound (b.site.correction (correctionOrbit T u)) (B*b.weight) := reg
  let z : ScalePatch m (shiftFactor c C) B ε := ⟨b,correctionOrbit T u,⟨_,_,_,_,point⟩,⟨ra.trans rc.le,ra.trans rm.le⟩,
    (mul_le_mul_of_nonneg_left b.weight_gain bp).trans (small R ⟨hr.1,rs⟩).1.le,sm,
    fun _ hx => low.four (mul_nonneg bp b.weight_pos.le) hx⟩
  let W₀ := b.site.background M A
  let X₀ := fun w : Labels × C2 => solutionField T w.1 b.site w.2
  suffices bounds : ∀ v : Labels, ‖v‖ ≤ 1 →
      WeightedSpatialOrders z.X L₀ b.a b.y ∧
      WeightedSpatialOrders z.gap H₀ b.a b.y ∧
      WeightedSpatialOrders (fun x => fderiv ℝ X₀ (u,x) (v,0)) J₂ b.a b.y ∧
      WeightedSpatialOrders (fun x => fderiv ℝ (metricDifferenceAt W₀ X₀) (u,x) (v,0))
        J₃ b.a b.y by
    obtain ⟨ex,eg,_⟩ := bounds 0 (by simp)
    exact ⟨ex,eg,fun v hv => (bounds v hv).2.2⟩
  intro v hv
  obtain ⟨bd,mass⟩ := (var u hu).1 b rfl rfl rfl v hv
  have law := data.response (by positivity) cOne tan spatial mixed v
  have back (x) : ContDiffAt ℝ ∞ (b.site.background M A) (u,x) := (model i o l t x).2
  have sv (x) (_ : x ∈ modeBall) : ContDiffAt ℝ ∞ (b.site.backgroundRate M A v u) x :=
    (((back x).fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(v,(0:C2))))).comp
      (f:=fun y => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  let a : FirstPatch m (shiftFactor c C) B ε U J₁ (c/4) (2*(C+c/4)) τ :=
    ⟨z,M,P,s,R,⟨hr.1,rt⟩,p,u,v,hv,atlas,info,rfl,rfl,
      parameterField (solutionField T) v u b.site,b.site.backgroundRate M A v u,
      law.closed b.site act u mid,sv,bd,mass wide,by
        intro x hx j
        have event : ∀ᶠ w in 𝓝 u, b.site.active (M w) :=
          Eventually.mono (isOpen_ball.mem_nhds mid) fun w hw =>
            act w (ball_subset_closedBall (ball_subset_ball (half_le_self (by positivity)) hw))
        exact (congrFun (law.eq b.site act (u,x) ⟨mid,hx⟩) j).trans
          (b.site.response_split event hx ((back x).differentiableAt (by simp)) T v j)⟩
  obtain ⟨de,ex,eg,ey,er⟩ := all a
  refine ⟨ex,eg,ey,er.local_congr ?_⟩
  intro x hx
  have mem : (u,x) ∈ spatialDomain (d/4/2) := ⟨mid,hx⟩
  have sx : ContDiffAt ℝ ∞ X₀ (u,x) :=
    (smooth b.site act).1.contDiffAt ((spatialDomain_open _).mem_nhds mem)
  have un : ∀ᶠ w in 𝓝 (u,x), UnitWedge (W₀ w + X₀ w) := by
    filter_upwards [(spatialDomain_open _).mem_nhds mem] with w hw
    have sub : w.1 ∈ closedBall (0:Labels) (d/4) :=
      ball_subset_closedBall (ball_subset_ball (half_le_self (by positivity)) hw.1)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pt⟩ := data.sol w.1 sub
    exact unitWedge_of_gram b.site.i
      (pt.local_gram b.site.i b.site.o b.site.hr b.site.ht (act w.1 sub hw.2))
  exact metricDifferenceAt_rate W₀ X₀ ((back x).differentiableAt (by simp))
    (sx.differentiableAt (by simp)) (de x hx) un (v,0)

end Ricci5.Kummer.Forms.IndependentMarking
