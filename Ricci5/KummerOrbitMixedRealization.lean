import Ricci5.KummerOrbitMixedMetric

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
local instance instMixedRealizationTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator




def MixedCover (M : Labels → IndependentMarking) (T : CorrectionMap)
    (u : Labels) (R θ : ℝ) (E : ℕ → ℕ → ℝ) : Prop :=
  (M u).ScaleCover (R^8) θ fun y i o r t =>
    let X := fun z : Labels × C2 => patchLimit i o r t (correctionOrbit T z.1) z.2
    ∀ l, ShortLabels l →
      WeightedSpatialOrders (fun x => relativeJet l X (u,x)) (E l.length) (R^8) y

def MixedMetricCover (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : CorrectionMap) (u : Labels) (R θ : ℝ) (E F : ℕ → ℕ → ℝ) : Prop :=
  (M u).ScaleCover (R^8) θ fun y i o r t =>
    let W := fun z : Labels × C2 => (M z.1).approximateTriple (A z.1) i o r t z.2
    let X := fun z : Labels × C2 => patchLimit i o r t (correctionOrbit T z.1) z.2
    ∀ l, ShortLabels l →
      WeightedSpatialOrders (fun x => relativeJet l X (u,x)) (E l.length) (R^8) y ∧
      WeightedSpatialOrders (fun x => relativeJet l (metricDifferenceAt W X) (u,x))
        (F l.length) (R^8) y

theorem weighted_mixed_metric_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ U : ℝ, ∃ S G E F J₁ J₂ J₃ L₀ H₀ : ℕ → ℝ,
    ∃ E₂ F₂ : ℕ → ℕ → ℝ, (∀ k n, 0 ≤ F₂ k n) ∧ (∀ k n, 0 ≤ E₂ k n) ∧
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
      (∀ u ∈ ball (0:Labels) (min (d/8) (c/4)),
        MixedMetricCover M (fun w => normalizer (R^8) (p+w)) T u R θ E₂ F₂) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by

  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E,F,J₁,J₂,J₃,L₀,H₀,
    j₃,l₀,h₀,j₂,up,j₁,pe,pf,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    weighted_metric_first_family hc hC
  let m := relativeFloor c
  let V := shiftFactor c C
  have mp := relativeFloor_pos hc
  have hv : 1 ≤ V := le_max_left _ _
  have vp := zero_lt_one.trans_le hv
  have kp := coreFactor_pos hc
  obtain ⟨ε,ep,lin⟩ := linear_patch_orders mp vp B
  obtain ⟨η,ηp,base⟩ := scale_patch_orders mp vp B
  obtain ⟨σ,σp,K₀,hK,de,near⟩ := metric_threshold mp V
  obtain ⟨ρ,pp,small⟩ := gain_small B 1 (lt_min ep (lt_min ηp σp))
  obtain ⟨sg,sgp,gg⟩ := scale_gram_mixed (d:=m) (by positivity : 0<c/4) vp (2*(C+c/4))
  choose gr grp gbd using gg
  obtain ⟨se,sep,gm⟩ := relative_gram_all_mass hc hC kp hv
  choose Q qp qbd using gm
  obtain ⟨sb,sbp,bg⟩ := background_mixed_orders hd mp C V
  choose J₀ j₀ jbd using bg
  obtain ⟨N₀,n₀,mass⟩ := natural_correction_mass (2*(C+c/4)) K L hl kp hv
  obtain ⟨τ,τp,region⟩ := relative_critical_region hc C K
  let cfg : JetConstants := ⟨m,V,d/4,coreFactor c,B,min ε (min η σ),min θ (1/64),mp,by positivity,
    hv,kp,lt_min tp (by norm_num),N₀,n₀,J₀,gr,Q,j₀,grp,qp,by
      intro t ht n
      obtain ⟨A,ap,bd⟩ := base t ht n
      exact ⟨A,ap,fun z => bd ⟨z.b,z.seq,z.sol,z.small,z.size.trans ((min_le_right _ _).trans (min_le_left _ _)),z.reg,z.low⟩⟩,
    fun z => lin (fun i => ⟨(z i).b,(z i).seq,(z i).sol,(z i).small,
      (z i).size.trans (min_le_left _ _),(z i).reg,(z i).low⟩)⟩
  choose E₂ e₂ ebd using mixed_constants cfg
  choose F₂ f₂ fbd using mixed_metric_constants cfg hK de
    (near ((min_le_right _ _).trans (min_le_right _ _)))
  have kl : 0 < coreRadius := coreRadius_pos
  refine ⟨d,min sg (min se (min sb (min r (min τ (min ρ (min coreRadius m)))))),K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E,F,J₁,J₂,J₃,L₀,H₀,E₂,F₂,f₂,e₂,
    j₃,l₀,h₀,j₂,up,j₁,pe,pf,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,
    lt_min sgp (lt_min sep (lt_min sbp (lt_min rp (lt_min τp (lt_min pp (lt_min kl mp)))))),hk,hl,?_⟩
  intro R hr p band
  obtain ⟨rg,h₁⟩ := lt_min_iff.mp hr.2
  obtain ⟨re,h₂⟩ := lt_min_iff.mp h₁
  obtain ⟨rb,h₃⟩ := lt_min_iff.mp h₂
  obtain ⟨rr,rest⟩ := lt_min_iff.mp h₃
  obtain ⟨rt,rest'⟩ := lt_min_iff.mp rest
  obtain ⟨rs,more⟩ := lt_min_iff.mp rest'
  obtain ⟨rc,rm⟩ := lt_min_iff.mp more
  have ha := pow_pos hr.1 8
  have ra : R^8 ≤ R := pow_le_of_le_one hr.1.le (rc.le.trans core_le_one) (by decide)
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,var,first,coord⟩ := fam R ⟨hr.1,rr⟩ p band
  refine ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,var,first,?_,coord⟩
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

  have charts : (M u).ScaleCover (R^8) θ fun y i o l t =>
      ∃ b : ScaleChart m V, b.y = y ∧ JetReady cfg M A T u R b ∧
        b.i = i ∧ b.o = o ∧ b.r = l ∧ b.t = t := by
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

    exact ⟨b,rfl,⟨rfl,rfl,rfl,⟨ra.trans rc.le,ra.trans rm.le⟩,wide,
      (mul_le_mul_of_nonneg_left b.weight_gain bp).trans (small R ⟨hr.1,rs⟩).1.le,sm,
      fun _ hx => low.four (mul_nonneg bp b.weight_pos.le) hx⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨cover'⟩ := scale_selection (M:=M) (S:=closedBall 0 (d/4)) (JetReady cfg M A T u R)
    (by
      intro y
      obtain ⟨_,_,_,_,_,_,_,_,_,_,b,ey,hb,_⟩ := charts y
      exact ⟨b,ey,hb,b.common hb.em atlas _⟩)
  obtain ⟨sm,tiny,shift⟩ := region R ⟨rp,rt⟩
  have sh := shift p band u uc.le (M u) s h
  obtain ⟨intg,_,bound⟩ := mass R ⟨rp,rc.le.trans core_le_one⟩ p u s
    (M u) P (T u) (sol u uh).2.2 (fun b => (relative_magnitude_strip band uc.le b).2) sh
  have normp : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (band b).2)
  have models : ∀ᶠ w in 𝓝 u, JointModel M A w := by
    filter_upwards [isOpen_ball.mem_nhds (show u ∈ ball (0:Labels) (d/2) from
      mem_ball_zero_iff.mpr (by linarith))] with w hw
    exact (joint w hw).2.1
  let a : JetFamily cfg := ⟨M,A,T,P,u,mid,R,rp,K,_,_,_,atlas,data,smooth,
    data.relative_response (by positivity) cOne tan spatial mixed,point,sh,sm,tiny,cover',
    ⟨intg,bound⟩,fun l hs ne => qbd l.length R ⟨rp,re⟩ M P s p u atlas band uc
      (info.mono fun _ hw => hw.1) l hs ne rfl,by
      intro b hb i n v hs hl x hx
      have reg : ContDiffAt ℝ ∞ (b.site.background M A) (u,x) :=
        (model b.i b.o b.r b.t x).2
      exact ⟨(relativeJet_smooth v reg).comp (f:=fun y => (u,y)) x
        (contDiffAt_const.prodMk contDiffAt_id),jbd i n R ⟨rp,rb⟩ M s p u normp
        (mem_ball_zero_iff.mpr (by linarith)) (fun w hw => (sol w hw).2.2.2.1)
        models b hb.em hb.er v hs hl x hx⟩,by
      intro b hb n l hs ne j x hx
      have bd := gbd l.length n R ⟨rp,rg⟩ M P s p u atlas info l hs rfl ne b hb.em hb.er
        hb.small j x (ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 2) hx))
      exact ⟨(bd [] (by simp [Short]) (Nat.zero_le _)).1,fun t ht len => (bd t ht len).2⟩⟩
  intro y
  obtain ⟨i,inst,o,l,t,eq,pr,pt,dom,geom,b,ey,hb,ei,eo,el,et⟩ := charts y
  subst i o l t
  refine ⟨_,inst,_,_,_,eq,pr,pt,dom,geom,?_⟩
  intro v hs
  let i : MixedIndex cfg v.length := ⟨a,b,hb,v,hs,rfl⟩
  have bz : WeightedSpatialOrders (fun x => relativeJet v (chartView (solutionField T) b.site) (u,x)) (E₂ v.length) b.a b.y := ebd v.length i
  have bgap : WeightedSpatialOrders (fun x => relativeJet v (metricDifferenceAt (b.site.background M A) (chartView (solutionField T) b.site)) (u,x)) (F₂ v.length) b.a b.y := fbd v.length i
  rw [hb.er,ey] at bz bgap
  exact ⟨bz,bgap⟩

theorem weighted_mixed_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ U : ℝ, ∃ S G E F J₁ J₂ J₃ L₀ H₀ : ℕ → ℝ,
    ∃ E₂ : ℕ → ℕ → ℝ, (∀ k n, 0 ≤ E₂ k n) ∧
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
      (∀ u ∈ ball (0:Labels) (min (d/8) (c/4)), MixedCover M T u R θ E₂) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by

  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E,F,J₁,J₂,J₃,L₀,H₀,E₂,_,_,e₂,
    j₃,l₀,h₀,j₂,up,j₁,pe,pf,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    weighted_mixed_metric_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E,F,J₁,J₂,J₃,L₀,H₀,E₂,e₂,
    j₃,l₀,h₀,j₂,up,j₁,pe,pf,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,var,first,both,coord⟩ := fam R hr p band
  refine ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,
    spatial,cm,tm,four,five,nine,mixed,smooth,obs,joint,sol,comp,var,first,?_,coord⟩
  intro u hu y
  obtain ⟨i,inst,o,l,t,eq,pr,pt,dom,geom,bd⟩ := both u hu y
  exact ⟨i,inst,o,l,t,eq,pr,pt,dom,geom,fun v hv => (bd v hv).1⟩

end Ricci5.Kummer.Forms.IndependentMarking
