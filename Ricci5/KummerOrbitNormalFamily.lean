import Ricci5.KummerOrbitCoreEstimate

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
local instance instNormalFamilyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator


def NormalCover (M : IndependentMarking) (Q : Tip → GlobalModeForm) (a θ d D : ℝ) (W : ℕ → ℝ) : Prop :=
  M.ScaleCover a θ fun y i o r t =>
    ∃ z : ScaleChart d D, z.M = M ∧ z.a = a ∧ z.y = y ∧ z.i = i ∧ z.o = o ∧
      z.r = r ∧ z.t = t ∧ z.width (min θ (1/64)) ∧ ∀ b k,
      ModeBound (z.site.read M (M.inAtlas (Q b))) (1/4) k (W k * normalWeight z b)


def TensorCover (M : IndependentMarking) (A : Mat) (seq : OrbitSeq) (Q : Tip → GlobalModeForm)
    (a θ d D : ℝ) (W : ℕ → ℝ) : Prop :=
  M.ScaleCover a θ fun y i o r t =>
    ∃ z : ScaleChart d D, z.M = M ∧ z.A = A ∧ z.a = a ∧ z.y = y ∧ z.i = i ∧ z.o = o ∧
      z.r = r ∧ z.t = t ∧ z.width (min θ (1/64)) ∧ ∀ b k,
      ModeBound (z.site.read M (M.inAtlas (Q b))) (1/4) k (W k * normalWeight z b) ∧
      ModeBound (z.site.tensorRead M A seq (Q b)) (1/4) k (W k * normalWeight z b)


def CoreCover (M : IndependentMarking) (A : Mat) (seq : OrbitSeq) (Q : Tip → GlobalModeForm)
    (a d D : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ N : ℝ, 0 < N → (N*a)^2 < (3*coreRadius/4)^2 → 2*(1+N^2)*a < d →
    ∀ b y, y ∈ modelZone b a N →
      ∃ (z : ScaleChart d D) (j : Bool), z.M = M ∧ z.A = A ∧ z.a = a ∧ z.y = y ∧
        z.InCore b j ∧ ∀ k, z.CoreBound b (Q b) seq k (W k)

theorem core_cover_radius {d : ℝ} (hd : 0 < d) {N : ℝ} (hn : 0 < N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ Ioo (0:ℝ) ρ,
      (N*a)^2 < (3*coreRadius/4)^2 ∧ 2*(1+N^2)*a < d := by
  refine ⟨min (3*coreRadius/4/N) (d/(2*(1+N^2))),by have := coreRadius_pos; positivity,?_⟩
  intro a ha
  obtain ⟨h,k⟩ := lt_min_iff.mp ha.2
  have l := (lt_div_iff₀ hn).mp h
  rw [mul_comm a] at l
  exact ⟨pow_lt_pow_left₀ l (mul_pos hn ha.1).le (by decide),
    (mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp k)⟩

theorem spatial_covers {M : IndependentMarking} {A : Mat} {seq : OrbitSeq}
    {Q : Tip → GlobalModeForm} {a θ d D : ℝ} {W : ℕ → ℝ}
    (cov : M.ScaleCover a θ fun y i o r t =>
      ∃ z : ScaleChart d D, z.M = M ∧ z.A = A ∧ z.a = a ∧ z.y = y ∧ z.i = i ∧ z.o = o ∧
        z.r = r ∧ z.t = t ∧ z.width (min θ (1/64)) ∧
        (∀ b k, ModeBound (z.site.read M (M.inAtlas (Q b))) (1/4) k (W k * normalWeight z b) ∧
          ModeBound (z.site.tensorRead M A seq (Q b)) (1/4) k (W k * normalWeight z b)) ∧
        ∀ b j, z.i = .cap b j → 2 * radiusAt z.a z.y ^ 2 < d*z.a →
          ∀ k, z.InCore b j ∧ z.CoreBound b (Q b) seq k (W k)) :
    M.TensorCover A seq Q a θ d D W ∧ M.CoreCover A seq Q a d D W := by
  constructor
  · intro y
    obtain ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,z,h,u,e,f,g,m,n,s,w,est,_⟩ := cov y
    exact ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,z,h,u,e,f,g,m,n,s,w,est⟩
  intro N _ small size b y hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,z,h,u,e,f,_,_,_,_,_,_,core⟩ := cov y
  rw [←e,←f] at hy
  rw [←e] at small size
  obtain ⟨⟨j,hj⟩,l⟩ := z.near_origin hy small size
  exact ⟨z,j,h,u,e,f,(core b j hj l 0).1,fun k => (core b j hj l k).2⟩

def SpatialModes (M : IndependentMarking) (P : BackgroundScale) (A : Mat) (seq : OrbitSeq)
    (ξ : Labels) (a θ d D : ℝ) (W : ℕ → ℝ) : Prop :=
  (∀ b side j, Integrable (M.fundamentalDensity A seq j b side) ∧
    (∫ z : ℂ, M.fundamentalDensity A seq j b side z) = ξ b j) ∧
  M.ParallelAtlas A seq ∧ M.OrientedMetric A seq ∧ M.RicciFlatAtlas A seq ∧
  (∃ K q E H, M.PointwiseSolution A a K q E H seq) ∧
  ∃ X F Q, M.GlobalModeData A seq (RealGeometry.smoothMetric P) X F Q ∧
    M.PeriodModes A seq F Q ξ ∧ (∀ b, M.ExceptionalDual b (F b)) ∧
    M.TensorCover A seq Q a θ d D W ∧ M.CoreCover A seq Q a d D W

theorem natural_tensor_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r θ : ℝ, ∃ W : ℕ → ℝ, 0 < d ∧ 0 < r ∧ 0 < θ ∧ (∀ k, 0 ≤ W k) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap), (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let A := normalizer (R^8) (p+u)
        let seq := correctionOrbit T u
        (M u).Realizes (relativePeriod (R^8) p u) s ∧
        (M u).SpatialModes P A seq (correctedPeriods (R^8) p u) (R^8) θ
          (relativeFloor c) (shiftFactor c C) W := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,_,_,_,_,_,_,_,tp,_,bp,_,hd,rp,_,_,fam⟩ :=
    joint_smooth_family hc hC
  let m := relativeFloor c
  let V := shiftFactor c C
  have mp : 0 < m := relativeFloor_pos hc
  have vp : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  have wp : 0 < min θ (1/64) := lt_min tp (by norm_num)
  obtain ⟨ε,η,ep,op,est⟩ := tensor_spatial_orders hc mp vp wp C K B
  choose U up ub using est (1/4) (by constructor <;> norm_num)
  obtain ⟨ε₁,η₁,e₁,o₁,ce⟩ := core_spatial_orders hc hC mp vp K B
  choose U₁ _ ub₁ using ce
  obtain ⟨ρ,pp,size⟩ := gain_small B 1 (lt_min ep e₁)
  have kl : 0 < coreRadius := coreRadius_pos
  refine ⟨min (d/8) (c/4),min r (min η (min η₁ (min ρ (min coreRadius m)))),θ,(fun k => max (U k) (U₁ k)),
    by positivity,by positivity,tp,fun k => le_max_of_le_left (up k),?_⟩
  intro R hr p band
  obtain ⟨hp,hr',hη,hη₁,hρ,rc,rm⟩ : 0 < R ∧ R < r ∧ R < η ∧ R < η₁ ∧ R < ρ ∧ R < coreRadius ∧ R < m := by
    simpa only [mem_Ioo,lt_min_iff] using hr
  have ha := pow_pos hp 8
  have ra : R^8 ≤ R := pow_le_of_le_one hp.le (rc.le.trans core_le_one) (by decide)
  obtain ⟨s,M,P,T,atlas,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,smooth,_,_,family,_⟩ :=
    fam R ⟨hp,hr'⟩ p band
  refine ⟨s,M,P,T,atlas,?_⟩
  intro u hu
  obtain ⟨ud,uc⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hu)
  have uh : u ∈ ball (0:Labels) d := mem_ball_zero_iff.mpr (by linarith)
  have mid : u ∈ ball (0:Labels) (d/4/2) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨per,h,det,hn,_,_,stay,_,_,sol,_,sp,_,_,_,_,_,par,ori,ric,_,_,X,F,Q,data,period,dual⟩ :=
    (family u uh).2.2
  have strip := relative_scale_band hc hp band uc.le h
  refine ⟨h,per,par,ori,ric,⟨K,_,_,_,sol⟩,X,F,Q,data,period,dual,spatial_covers ?_⟩
  intro y
  obtain ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,reg⟩ := sp y
  refine ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,?_⟩
  let b : ScaleChart m V := ⟨M u,relativePeriod (R^8) p u,s,normalizer (R^8) (p+u),h,det,hn,R^8,ha,strip,y,i,inst,o,l,t,eq,rp,tp,dom,by
    clear reg
    cases i with
    | cap => exact geom
    | window => exact ⟨geom.1,geom.2.2⟩⟩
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
  let z : ScalePatch m V B (min ε ε₁) := ⟨b,correctionOrbit T u,⟨K,_,_,_,sol⟩,⟨ra.trans rc.le,ra.trans rm.le⟩,
    (mul_le_mul_of_nonneg_left b.weight_gain bp).trans (size R ⟨hp,hρ⟩).1.le,sm,
    fun _ hx => low.four (mul_nonneg bp b.weight_pos.le) hx⟩
  have wide : b.width (min θ (1/64)) := by
    change min θ (1/64)^4 * radiusAt (R^8) y ^ 4 ≤ (l*t)^2
    have pos : 0 ≤ min θ (1/64) := wp.le
    clear reg
    cases i with
    | cap =>
      obtain ⟨_,_,_,h₁,h₂⟩ := geom
      rw [h₁,h₂]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos (min_le_right _ _) 4)
        (pow_nonneg (le_trans (pow_pos hp 8).le (radius_lower (pow_pos hp 8) y)) 4)).trans_eq (by ring)
    | window =>
      obtain ⟨_,h₁,h₂⟩ := geom
      rw [h₂,h₁]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos (min_le_left _ _) 4)
        (pow_nonneg (le_trans (pow_pos hp 8).le (radius_lower (pow_pos hp 8) y)) 4)).trans_eq (by ring)
  refine ⟨b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,wide,?_,?_⟩
  · intro i k
    obtain ⟨f,g⟩ := ub k R ⟨hp,hη⟩ band uc.le (z.loosen (min_le_left _ _))
      rfl rfl wide sol stay data i
    have l := mul_le_mul_of_nonneg_right (le_max_left (U k) (U₁ k)) (normalWeight_pos b i).le
    exact ⟨f.mono l,g.mono l⟩
  intro i j hit small k
  obtain ⟨inner,f,g⟩ := ub₁ k R ⟨hp,hη₁⟩ band uc.le (z.loosen (min_le_right _ _))
    rfl rfl rfl sol stay data i j hit small
  have l := mul_le_mul_of_nonneg_right (le_max_right (U k) (U₁ k)) (sq_nonneg b.a)
  exact ⟨inner,f.mono l,g.mono l⟩

theorem natural_normal_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r θ : ℝ, ∃ W : ℕ → ℝ, 0 < d ∧ 0 < r ∧ 0 < θ ∧ (∀ k, 0 ≤ W k) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap), (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let A := normalizer (R^8) (p+u)
        let seq := correctionOrbit T u
        (M u).Realizes (relativePeriod (R^8) p u) s ∧
        ∃ X F Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X F Q ∧
          (M u).PeriodModes A seq F Q (correctedPeriods (R^8) p u) ∧
          (∀ b, (M u).ExceptionalDual b (F b)) ∧
          (M u).NormalCover Q (R^8) θ (relativeFloor c) (shiftFactor c C) W := by
  obtain ⟨d,r,θ,W,dp,rp,tp,wp,f⟩ := natural_tensor_family hc hC
  refine ⟨d,r,θ,W,dp,rp,tp,wp,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,reg⟩ := f R hr p band
  refine ⟨s,M,P,T,atlas,?_⟩
  intro u hu
  obtain ⟨h,_,_,_,_,_,X,F,Q,data,period,dual,cov,_⟩ := reg u hu
  refine ⟨h,X,F,Q,data,period,dual,?_⟩
  intro y
  obtain ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,z,e,_,a,b,c,d,m,n,w,est⟩ := cov y
  exact ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,z,e,a,b,c,d,m,n,w,fun b j => (est b j).1⟩

end Ricci5.Kummer.Forms.IndependentMarking
