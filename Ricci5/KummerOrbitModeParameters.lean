import Ricci5.KummerOrbitModeRateCover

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
local instance instModeParametersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator

variable {P : BackgroundScale} {R : ℝ}

/-- The slice retains the actual periods, harmonic forms, and uniform initial energy. -/
def ModeSlice.AtPeriod (s : ModeSlice P R) (ξ : Labels) (L : ℝ) : Prop :=
  (∀ b side j, Integrable (s.M.fundamentalDensity s.A s.seq j b side) ∧
    (∫ z, s.M.fundamentalDensity s.A s.seq j b side z) = ξ b j) ∧
  s.M.ParallelAtlas s.A s.seq ∧ s.M.OrientedMetric s.A s.seq ∧ s.M.RicciFlatAtlas s.A s.seq ∧
  s.M.PeriodModes s.A s.seq s.F s.Q ξ ∧ (∀ b, s.M.ExceptionalDual b (s.F b)) ∧
  ∀ b, Integrable (s.energy (s.error b)) flatMeasure ∧
    (∫ y, s.energy (s.error b) y ∂flatMeasure) ≤ L * (R^8)^4

theorem natural_mode_fields {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J K : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale) (T : CorrectionMap),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (2*d) ∧
      (∀ s : Labels → ModeSlice P R, (∀ u ∈ ball (0:Labels) d,
        (s u).M = M u ∧ (s u).A = normalizer (R^8) (p+u) ∧
          (s u).seq = correctionOrbit T u ∧ (s u).inBand (relativeFloor c) (shiftFactor c C)) →
        ModeTripleRate s (ball 0 d) (relativeFloor c) (shiftFactor c C) B ∧
        SiteRate ModeSlice.orbitSite s (ball 0 d) (relativeFloor c) (shiftFactor c C) (J*(R^8)^2)) ∧
      ∀ u ∈ ball (0:Labels) d, ∃ s : ModeSlice P R,
        s.M = M u ∧ s.σ = σ ∧ s.p = relativePeriod (R^8) p u ∧
        s.A = normalizer (R^8) (p+u) ∧ s.seq = correctionOrbit T u ∧
        s.inBand (relativeFloor c) (shiftFactor c C) ∧ s.K = K ∧
        (∀ b j, s.A j ⬝ᵥ s.p b = correctedPeriods (R^8) p u b j) ∧
        s.AtPeriod (correctedPeriods (R^8) p u) L := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,U,S,G,E₀,F,J₁,J₂,j₂,_,j₁,_,_,_,_,
    _,_,_,_,_,_,_,_,_,hd,rp,_,_,fam⟩ :=
    weighted_first_family hc hC
  obtain ⟨ε,ep,cmp⟩ := comparison_uniform hc C
  obtain ⟨δ,E,dp,lp,err⟩ := comparison_error_uniform hc C K
  obtain ⟨η,op,sm⟩ := gain_small |K| 1 (by norm_num : (0:ℝ) < 1/8)
  let m := min (d/8) (c/4)
  have mp : 0 < m := by unfold m; positivity
  have md : m ≤ d/8 := min_le_left _ _
  have cp : 0 < coreRadius := coreRadius_pos
  have fp := relativeFloor_pos hc
  refine ⟨m,min r (min ε (min δ (min η (min coreRadius (relativeFloor c))))),E,J₁ 0 + J₂ 0,J₂ 0,K,
    mp,by positivity,lp,add_nonneg (j₁ 0) (j₂ 0),j₂ 0,?_⟩
  intro R hr p band
  obtain ⟨hp,hr',he,hδ,hη,rc,rf⟩ : 0 < R ∧ R < r ∧ R < ε ∧ R < δ ∧ R < η ∧ R < coreRadius ∧ R < relativeFloor c := by
    simpa only [mem_Ioo,lt_min_iff] using hr
  obtain ⟨σ,M,P,T,atlas,_,_,_,_,_,_,_,_,_,var,_,_,_,_,_,_,_,_,_,_,_,smooth,_,_,family,_,seed,first,_⟩ :=
    fam R ⟨hp,hr'⟩ p band
  refine ⟨σ,M,P,T,atlas,?_,?_,?_⟩
  · intro w act
    have l : ∀ v ∈ closedBall (0:Labels) (d/4), w.active (M v) := by
      intro v _
      have base : w.active (M 0) := act 0 (mem_closedBall_self (by positivity))
      unfold ModeSite.active zoomDomain activeChart at base ⊢
      rwa [atlas v,←atlas 0]
    obtain ⟨j,k,z⟩ := smooth w l
    have sub : spatialDomain (2*m/2) ⊆ spatialDomain (d/4/2) :=
      Set.prod_mono (ball_subset_ball (by linarith)) (Subset.refl _)
    exact ⟨j.mono sub,k.mono sub,fun a b => (z a b).mono sub⟩
  · intro s matchAt
    have ra : R^8 ≤ R := pow_le_of_le_one hp.le (rc.le.trans core_le_one) (by decide)
    exact rates_of_cover var smooth atlas (by positivity)
      ⟨ra.trans rc.le,ra.trans rf.le⟩ (j₂ 0) isOpen_ball (ball_subset_ball (by linarith))
      (fun u hu => (seed u hu).1) first matchAt
  intro u hu
  have ud := mem_ball_zero_iff.mp hu
  have uh : u ∈ ball (0:Labels) d := mem_ball_zero_iff.mpr (by linarith)
  have uc : ‖u‖ ≤ c/4 := ud.le.trans (min_le_right _ _)
  obtain ⟨per,h,det,hn,_,_,stay,_,_,sol,_,_,_,_,_,_,_,par,ori,ric,_,_,X,F,Q,data,period,dual⟩ :=
    (family u uh).2.2
  have small : |K * gain (R^8)| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ gain (R^8) from Real.rpow_nonneg (by positivity) _)]
    exact (sm R ⟨hp,hη⟩).1.le
  let s : ModeSlice P R := ⟨M u,atlas u,relativePeriod (R^8) p u,σ,normalizer (R^8) (p+u),
    correctionOrbit T u,K,_,_,_,X,F,Q,hp,h,det,hn,small,
    fun b => (cmp R ⟨hp,he⟩ band uc h b).1,sol,data⟩
  refine ⟨s,rfl,rfl,rfl,rfl,rfl,relative_scale_band hc hp band uc h,rfl,?_,per,par,ori,ric,period,dual,
    err R ⟨hp,hδ⟩ band uc h det sol hn stay data⟩


  intro b j
  have a := data.seedMoment_eq sol h det (pow_pos hp 8) stay b j
  rw [period.moments] at a
  change (normalizer (R^8) (p+u)) j ⬝ᵥ relativePeriod (R^8) p u b = _
  linarith only [a]

theorem natural_mode_rates {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale) (T : CorrectionMap),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (2*d) ∧
      (∀ s : Labels → ModeSlice P R, (∀ u ∈ ball (0:Labels) d,
        (s u).M = M u ∧ (s u).A = normalizer (R^8) (p+u) ∧
          (s u).seq = correctionOrbit T u ∧ (s u).inBand (relativeFloor c) (shiftFactor c C)) →
        ModeTripleRate s (ball 0 d) (relativeFloor c) (shiftFactor c C) B) ∧
      ∀ u ∈ ball (0:Labels) d, ∃ s : ModeSlice P R,
        s.M = M u ∧ s.σ = σ ∧ s.p = relativePeriod (R^8) p u ∧
        s.A = normalizer (R^8) (p+u) ∧ s.seq = correctionOrbit T u ∧
        s.inBand (relativeFloor c) (shiftFactor c C) ∧ s.AtPeriod (correctedPeriods (R^8) p u) L := by
  obtain ⟨d,r,L,B,_,_,dp,rp,lp,bp,_,f⟩ := natural_mode_fields hc hC
  refine ⟨d,r,L,B,dp,rp,lp,bp,?_⟩
  intro R hr p band
  obtain ⟨σ,M,P,T,a,j,h,k⟩ := f R hr p band
  refine ⟨σ,M,P,T,a,j,fun s hs => (h s hs).1,?_⟩
  intro u hu
  obtain ⟨s,e,l,q,g,o,b,_,_,t⟩ := k u hu
  exact ⟨s,e,l,q,g,o,b,t⟩

theorem natural_mode_slices {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale) (T : CorrectionMap),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (2*d) ∧
      ∀ u ∈ ball (0:Labels) d, ∃ s : ModeSlice P R,
        s.M = M u ∧ s.σ = σ ∧ s.p = relativePeriod (R^8) p u ∧
        s.A = normalizer (R^8) (p+u) ∧ s.seq = correctionOrbit T u ∧
        s.AtPeriod (correctedPeriods (R^8) p u) L := by
  obtain ⟨d,r,L,_,dp,rp,lp,_,f⟩ := natural_mode_rates hc hC
  refine ⟨d,r,L,dp,rp,lp,?_⟩
  intro R hr p band
  obtain ⟨σ,M,P,T,a,j,_,h⟩ := f R hr p band
  refine ⟨σ,M,P,T,a,j,?_⟩
  intro u hu
  obtain ⟨t,em,es,ep,ea,eq,_,w⟩ := h u hu
  exact ⟨t,em,es,ep,ea,eq,w⟩

theorem prescribed_mode_fields {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J K H : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ H ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      ModeTripleRate s (ball 0 d) (relativeFloor c) (shiftFactor c C) B ∧
      SiteRate ModeSlice.orbitSite s (ball 0 d) (relativeFloor c) (shiftFactor c C) (J * (R^8)^2) ∧
      (∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        ‖(s u).p - (s v).p‖ ≤ H * ‖u-v‖ * (R^8)^2) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).K = K ∧ ∀ b j,
        (s u).A j ⬝ᵥ (s u).p b = relativePeriod (R^8) p u b j) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      ∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L := by
  obtain ⟨d,r,L,B,J,N,dp,rp,lp,bp,jp,f⟩ := natural_mode_fields hc hC
  obtain ⟨ε,K,ep,kp,shift⟩ := shifts (C:=C) dp
  have kp₁ := kp 1
  refine ⟨d/2,min r (min ε 1),L,B*(K 1+1),J*(K 1+1),N,K 1+1,
    by positivity,by positivity,lp,by positivity,by positivity,by positivity,?_⟩
  intro R hR p band
  obtain ⟨hr,he,h1⟩ : R < r ∧ R < ε ∧ R < 1 := by simpa only [lt_min_iff] using hR.2
  have re : R^8 < ε := lt_of_le_of_lt (pow_le_of_le_one hR.1.le h1.le (by decide)) he
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun b => (mag_sup _).1.trans (band b).2
  let v := preimageShift (R^8) p
  obtain ⟨σ,M,P,T,atlas,joint,rate,reg⟩ := f R ⟨hR.1,hr⟩ p band
  have : Nonempty (ModeSlice P R) := ⟨(reg 0 (mem_ball_self dp)).choose⟩
  choose! s hs using reg
  have law := rate s (by
    intro u hu
    obtain ⟨a,_,_,b,c',e,_⟩ := hs u hu
    exact ⟨a,b,c',e⟩)
  have sub := shift (R^8) ⟨pow_pos hR.1 8,re⟩ p np
  have sh (u) (hu : u ∈ ball (0:Labels) (d/2)) :
      v u ∈ ball (0:Labels) d ∧ DifferentiableAt ℝ v u ∧ ‖fderiv ℝ v u‖ ≤ K 1+1 := by
    obtain ⟨hv,sm,_,_,_,_,bd⟩ := sub u hu
    exact ⟨hv,sm.differentiableAt (by simp),
      shift_rate_at (pow_le_one₀ hR.1.le h1.le) (pow_pos hR.1 8).le sm kp₁.le (bd 1)⟩
  refine ⟨σ,M,P,T,s ∘ v,atlas,by rwa [show 4*(d/2) = 2*d by ring],
    law.1.comp bp sh,?_,?_,?_,?_,?_⟩
  · rw [mul_right_comm J]
    exact law.2.comp (by positivity) sh
  · intro u hu w hw
    have bd := (convex_ball (0:Labels) (d/2)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜:=ℝ) (f:=v) (fun i hi => (sh i hi).2.1) (fun i hi => (sh i hi).2.2) hw hu
    have eq : (s (v u)).p - (s (v w)).p = (R^8)^2 • (v u - v w) := by
      rw [(hs _ (sh u hu).1).2.2.1,(hs _ (sh w hw).1).2.2.1]
      change (R^8)^2 • (p+v u) - (R^8)^2 • (p+v w) = _
      rw [←smul_sub,add_sub_add_left_eq_sub]
    rw [Function.comp_apply,Function.comp_apply,eq,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right bd (sq_nonneg _)
  · intro u hu
    obtain ⟨hv,_,_,eq,_⟩ := sub u hu
    obtain ⟨_,_,_,_,_,_,k,cal,_⟩ := hs (v u) hv
    have e : correctedPeriods (R^8) p (v u) = relativePeriod (R^8) p u := by
      unfold correctedPeriods v
      rw [eq]
      rfl
    rw [e] at cal
    exact ⟨k,cal⟩
  · intro u hu
    exact (hs (v u) (sub u hu).1).2.2.2.2.2.1
  intro u hu
  obtain ⟨hv,sm,_,eq,_⟩ := shift (R^8) ⟨pow_pos hR.1 8,re⟩ p np u hu
  have e : correctedPeriods (R^8) p (v u) = relativePeriod (R^8) p u := by
    unfold correctedPeriods v
    rw [eq]
    rfl
  obtain ⟨a,b,c',e₁,t,_,_,_,h⟩ := hs (v u) hv
  rw [e] at h
  exact ⟨by rwa [show 2*(d/2) = d by ring],sm,a,b,c',e₁,t,h⟩

theorem prescribed_mode_rates {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      ModeTripleRate s (ball 0 d) (relativeFloor c) (shiftFactor c C) B ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      ∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L := by
  obtain ⟨d,r,L,B,_,_,_,dp,rp,lp,bp,_,_,f⟩ := prescribed_mode_fields hc hC
  refine ⟨d,r,L,B,dp,rp,lp,bp,?_⟩
  intro R hr p band
  obtain ⟨σ,M,P,T,s,a,j,h,_,_,_,u,t⟩ := f R hr p band
  exact ⟨σ,M,P,T,s,a,j,h,u,t⟩

theorem prescribed_mode_slices {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      ∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L := by
  obtain ⟨d,r,L,_,dp,rp,lp,_,f⟩ := prescribed_mode_rates hc hC
  refine ⟨d,r,L,dp,rp,lp,?_⟩
  intro R hr p band
  obtain ⟨σ,M,P,T,s,a,j,_,_,h⟩ := f R hr p band
  exact ⟨σ,M,P,T,s,a,j,h⟩

variable {s t : ModeSlice P R} {p u v : Labels} {L : ℝ}

theorem ModeSlice.AtPeriod.moment_delta
    (hs : s.AtPeriod (relativePeriod (R^8) p u) L)
    (ht : t.AtPeriod (relativePeriod (R^8) p v) L) (a : ℝ) (b : Tip) :
    a • (s.M.seedMoment s.A s.seq b - t.M.seedMoment t.A t.seq b) =
      (-((R^8)^2)/2) • ((a • (u-v)) b) := by
  funext j
  simp only [Pi.smul_apply,Pi.sub_apply,hs.2.2.2.2.1.moments,ht.2.2.2.2.1.moments,
    relativePeriod,Pi.add_apply,smul_eq_mul]
  ring

theorem ModeSlice.AtPeriod.moment_bound
    (hs : s.AtPeriod (relativePeriod (R^8) p u) L)
    (ht : t.AtPeriod (relativePeriod (R^8) p v) L) {a : ℝ}
    (ha : ‖a • (u-v)‖ ≤ 1) (b : Tip) :
    rowSquare (a • (s.M.seedMoment s.A s.seq b - t.M.seedMoment t.A t.seq b)) ≤
      3/4 * (R^8)^4 := by
  rw [hs.moment_delta ht]
  have h (j : Fin 3) : |((-((R^8)^2)/2) • ((a • (u-v)) b)) j| ≤ (R^8)^2/2 := by
    have i := (norm_le_pi_norm ((a • (u-v)) b) j).trans ((norm_le_pi_norm _ b).trans ha)
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) i
  exact (rowSquare_le h).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
