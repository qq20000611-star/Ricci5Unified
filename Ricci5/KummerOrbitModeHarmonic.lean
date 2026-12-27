import Ricci5.KummerOrbitErrorSecants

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
local instance instModeHarmonicTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} (s t : ModeSlice P R)

def ModeSlice.harmonic (b : Tip) := s.M.inAtlas (s.F b)

theorem ModeSlice.harmonic_pair (b : Tip) :
    s.M.representsPair (s.harmonic b) (t.harmonic b) (-1/2) := by
  have h := (s.mixed_rep t b b).change_atlas (t.same_atlas s)
  simp only [ite_true] at h
  have eq : s.M.modePairing (s.harmonic b) (t.harmonic b) =ᵐ[flatMeasure]
      s.M.modePairing (s.M.representativeField b (s.X b)) (t.M.representativeField b (t.X b)) := by
    filter_upwards [(s.data.full b).in_frame,(t.data.full b).in_frame] with y a c
    rw [modePairing,harmonic,harmonic,a,c]
    rfl
  exact ⟨h.1.congr eq.symm,(integral_congr_ae eq).trans h.2⟩

theorem ModeSlice.harmonic_rows (b : Tip) :
    ∀ᵐ y ∂flatMeasure, s.rows (s.harmonic b) y = s.M.seedMoment s.A s.seq b := by
  filter_upwards [(s.data.full b).in_frame,(s.data.weak b).equation] with y hy eq
  funext j
  simp only [rows,harmonic,hy,eq]

theorem ModeSlice.harmonic_probe (b : Tip) {V : WedgeTest} (h : s.M.ClosedProbe V) :
    Integrable (s.M.modePairing (t.harmonic b) (s.M.atFrame V)) flatMeasure := by
  have p := (t.data.exceptional_dual t.sol t.realises t.det b V
    (h.change_atlas (s.same_atlas t))).2
  rw [atFrame_change (s.same_atlas t)]
  exact (p.change_atlas (t.same_atlas s)).1

theorem ModeSlice.harmonic_mass (b : Tip) :
    Integrable (s.energy (s.harmonic b)) flatMeasure ∧
    7 * (∫ y, s.energy (s.harmonic b) y ∂flatMeasure) ≤
      64 * rowSquare (s.M.seedMoment s.A s.seq b) + 4 := by
  have k := s.harmonic_pair s b
  have m := s.energy_of_pairs k.1 (fun _ h => s.harmonic_probe s b h)
  have d := s.integrated_coercive k m
    (integrable_const (rowSquare (s.M.seedMoment s.A s.seq b)))
    ((s.harmonic_rows b).mono (fun y hy => (congrArg rowSquare hy).le))
  refine ⟨d.1,d.2.trans_eq ?_⟩
  simp only [integral_const,probReal_univ,one_smul]
  ring

def ModeSlice.harmonicDifference (a : ℝ) (b : Tip) :=
  a • (s.harmonic b - t.harmonic b)

theorem ModeSlice.harmonic_null (a : ℝ) (b : Tip) :
    s.M.representsPair (s.harmonicDifference t a b) (s.harmonicDifference t a b) 0 := by
  let Y := s.harmonic b - t.harmonic b
  have h (u v : ModeSlice P R) : s.M.representsPair (u.harmonic b) (v.harmonic b) (-1/2) :=
    (u.harmonic_pair v b).change_atlas (u.same_atlas s)
  have j : s.M.representsPair Y Y 0 := by
    simpa only [sub_self] using! ((h s s).sub_left (h t s)).symm.sub_left
      ((h s t).sub_left (h t t)).symm
  have e : s.M.modePairing (s.harmonicDifference t a b) (s.harmonicDifference t a b) =
      fun y => a * (a * s.M.modePairing Y Y y) := by
    funext y
    change framePair (s.M.atlas.frame y) (a • Y y) (a • Y y) = _
    rw [framePair_smul,framePair_swap,framePair_smul]
    rfl
  unfold representsPair
  rw [e]
  exact ⟨(j.1.const_mul _).const_mul _,by rw [integral_const_mul,integral_const_mul,j.2,mul_zero,mul_zero]⟩

theorem ModeSlice.harmonic_measurable (a : ℝ) (b : Tip) :
    AEStronglyMeasurable (s.energy (s.harmonicDifference t a b)) flatMeasure := by
  apply s.energy_of_pairs (s.harmonic_null t a b).1
  intro V hv
  have e : s.M.modePairing (s.harmonicDifference t a b) (s.M.atFrame V) =
      fun y => a * ((s.M.modePairing (s.harmonic b) (s.M.atFrame V) -
        s.M.modePairing (t.harmonic b) (s.M.atFrame V)) y) := by
    funext y
    simp only [modePairing,harmonicDifference,Pi.smul_apply,Pi.sub_apply,framePair_smul,framePair_sub]
  rw [e]
  exact ((s.harmonic_probe s b hv).sub (s.harmonic_probe t b hv)).const_mul _


variable {s t} {p u v : Labels} {L B C a : ℝ}

def harmonicMassLimit (C : ℝ) := (64 * (3 * (C/2)^2) + 4)/7

theorem ModeSlice.AtPeriod.harmonic_bound (h : s.AtPeriod (relativePeriod (R^8) p u) L)
    (hr : R ≤ 1) (hc : ‖p+u‖ ≤ C) (b : Tip) :
    (∫ y, s.energy (s.harmonic b) y ∂flatMeasure) ≤ harmonicMassLimit C := by
  have r := pow_le_one₀ (pow_pos s.pos 8).le (pow_le_one₀ s.pos.le hr) (n:=2)
  have bd (j) : |s.M.seedMoment s.A s.seq b j| ≤ C/2 := by
    rw [h.2.2.2.2.1.moments,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
      relativePeriod,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_of_le_one_left (abs_nonneg _) r).trans ((norm_le_pi_norm ((p+u) b) j).trans
      ((norm_le_pi_norm _ b).trans hc))
  unfold harmonicMassLimit
  linarith only [(s.harmonic_mass b).2,rowSquare_le bd]

def harmonicRateLimit (B C : ℝ) := 128/7 * (3/4 + B * harmonicMassLimit C)

theorem ModeSlice.AtPeriod.harmonic_step
    (hs : s.AtPeriod (relativePeriod (R^8) p u) L)
    (ht : t.AtPeriod (relativePeriod (R^8) p v) L)
    (hr : R ≤ 1) (hc : ‖p+v‖ ≤ C) (bp : 0 ≤ B)
    (cost : ∀ y, s.tripleCost t a y ≤ B) (scale : ‖a • (u-v)‖ ≤ 1) (b : Tip) :
    Integrable (s.energy (s.harmonicDifference t a b)) flatMeasure ∧
      (∫ y, s.energy (s.harmonicDifference t a b) y ∂flatMeasure) ≤ harmonicRateLimit B C := by
  let A := 3/4 * (R^8)^4
  let E := t.energy (t.harmonic b)
  have i := integrable_const (μ:=flatMeasure) A
  have j : Integrable E flatMeasure := (t.harmonic_mass b).1
  have k := j.const_mul B
  have q := (i.add k).const_mul 2
  have src : ∀ᵐ y ∂flatMeasure, rowSquare (s.rows (s.harmonicDifference t a b) y) ≤
      2 * (A + B * E y) := by
    filter_upwards [s.harmonic_rows b,t.harmonic_rows b] with y e f
    rw [harmonicDifference,s.difference_rows t,e,f,mul_add]
    apply (rowSquare_sub _ _).trans
    apply add_le_add (mul_le_mul_of_nonneg_left (hs.moment_bound ht scale b) (by norm_num))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [mul_comm B]
    exact (s.mixed_bound t a (t.harmonic b) y).trans
      (mul_le_mul_of_nonneg_left (cost y) (t.energy_nonneg _ _))
  obtain ⟨ig,bd⟩ := s.integrated_coercive (s.harmonic_null t a b)
    (s.harmonic_measurable t a b) q src
  rw [integral_const_mul,integral_add' i k,integral_const_mul B] at bd
  simp only [integral_const,probReal_univ,one_smul,mul_zero,sub_zero] at bd
  have l : (∫ y, E y ∂flatMeasure) ≤ harmonicMassLimit C := ht.harmonic_bound hr hc b
  have ap : A ≤ 3/4 := mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (pow_pos s.pos 8).le (pow_le_one₀ s.pos.le hr))
  refine ⟨ig,?_⟩
  unfold harmonicRateLimit
  linarith only [bd,ap,mul_le_mul_of_nonneg_left l bp]


theorem ModeSlice.cut_measurable (s t : ModeSlice P R) (a : ℝ) (b : Tip) :
    AEStronglyMeasurable (s.energy (s.cutDifference t a b)) flatMeasure := by
  have k : s.M.representsPair (s.cutDifference t a b) (s.cutDifference t a b) 0 :=
    representsPair.change_atlas (t.same_atlas s) (r:=0) (s.cut_null t a b)
  apply s.energy_of_pairs k.1
  intro V hv
  have p (w : ModeSlice P R) : s.M.representsPair (w.M.comparisonField b) (s.M.atFrame V)
      ((-1/2) * ∫ z, restrictionDensity V b false z) := by
    apply representsPair.change_atlas (w.same_atlas s)
    have h := hv.change_atlas (s.same_atlas w)
    unfold representsPair
    rw [atFrame_change (s.same_atlas w),comparison_regular_pair h.1]
    exact (comparison_dual (w.shell b) h.collar).symm
  have e : s.M.modePairing (s.cutDifference t a b) (s.M.atFrame V) =
      fun y => a * s.M.modePairing (s.M.comparisonField b - t.M.comparisonField b) (s.M.atFrame V) y :=
    funext fun _ => framePair_smul _ _ _ _
  rw [e]
  exact ((p s).sub_left (p t)).1.const_mul a

def cutoffRateLimit (B J : ℝ) := 128/7 * (J + B * cutMassLimit)

theorem ModeSlice.FirstEstimate.cut_step {J E : ℝ}
    (h : s.FirstEstimate t a B L J E) (hr : R ≤ 1) (bp : 0 ≤ B) (jp : 0 ≤ J) (b : Tip) :
    Integrable (s.energy (s.cutDifference t a b)) flatMeasure ∧
    (∫ y, s.energy (s.cutDifference t a b) y ∂flatMeasure) ≤ cutoffRateLimit B J := by
  have k : s.M.representsPair (s.cutDifference t a b) (s.cutDifference t a b) 0 :=
    representsPair.change_atlas (t.same_atlas s) (r:=0) (s.cut_null t a b)
  obtain ⟨i,l,_,_⟩ := h.squared b
  obtain ⟨j,l'⟩ := t.cut_mass b
  have q := (i.add (j.const_mul B)).const_mul 2
  have bd : ∀ᵐ y ∂flatMeasure, rowSquare (s.rows (s.cutDifference t a b) y) ≤
      2*(s.projectionCost t a b y + B * t.M.comparisonEnergy b y) := by
    filter_upwards with y
    have e (w : ModeSlice P R) : w.rows (w.M.comparisonField b) y = w.projection b y :=
      funext fun z => w.sol.comparison_transfer b y z
    rw [cutDifference,s.difference_rows t,e,e,mul_add]
    apply (rowSquare_sub _ _).trans
    apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by norm_num))
    have u := s.mixed_bound t a (t.M.comparisonField b) y
    rw [energy,t.M.comparisonField_energy,mul_comm] at u
    exact u.trans (mul_le_mul_of_nonneg_right (h.1.1 y) (comparisonEnergy_nonneg t.realises b y))
  obtain ⟨ig,z⟩ := s.integrated_coercive k (s.cut_measurable t a b) q bd
  rw [integral_const_mul,integral_add' i (j.const_mul B),integral_const_mul B] at z
  have w := l.trans (mul_le_of_le_one_right jp
    (pow_le_one₀ (pow_pos s.pos 8).le (pow_le_one₀ s.pos.le hr)))
  refine ⟨ig,?_⟩
  unfold cutoffRateLimit
  linarith only [z,w,mul_le_mul_of_nonneg_left l' bp]


def ModeSlice.HarmonicEstimate (s t : ModeSlice P R) (a B L J E U V : ℝ) : Prop :=
  s.FirstEstimate t a B L J E ∧ ∀ b,
    Integrable (s.energy (s.harmonicDifference t a b)) flatMeasure ∧
    (∫ y, s.energy (s.harmonicDifference t a b) y ∂flatMeasure) ≤ U ∧
    Integrable (s.energy (s.cutDifference t a b)) flatMeasure ∧
    (∫ y, s.energy (s.cutDifference t a b) y ∂flatMeasure) ≤ V

open scoped Matrix.Norms.Operator

/-- The actual full harmonic representative and the cutoff have bounded
normalized increments. Their difference has the stronger O(a²) L² estimate. -/
theorem prescribed_harmonic_secants_cover {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E U V : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 ≤ V ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨d,r,L,B,J,E,dp,rp,lp,bp,jp,ep,f⟩ := prescribed_error_secants_cover hc hC
  refine ⟨d,min r 1,L,B,J,E,harmonicRateLimit B (C+d),cutoffRateLimit B J,dp,
    by positivity,lp,bp,jp,ep,by unfold harmonicRateLimit harmonicMassLimit; positivity,
    by unfold cutoffRateLimit cutMassLimit; positivity,?_⟩
  intro R hr p band
  obtain ⟨rr,rl⟩ := lt_min_iff.mp hr.2
  obtain ⟨σ,M,P,T,s,atlas,joint,sites,sizes,reg,est⟩ := f R ⟨hr.1,rr⟩ p band
  refine ⟨σ,M,P,T,s,atlas,joint,sites,sizes,reg,?_⟩
  intro u hu v hv
  have per (w) (hw : w ∈ ball (0:Labels) d) :
      (s w).AtPeriod (relativePeriod (R^8) p w) L := (reg w hw).2.2.2.2.2.2.2
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun b => (mag_sup _).1.trans (band b).2
  have pv := (norm_add_le p v).trans (add_le_add np (mem_ball_zero_iff.mp hv).le)
  have h (a : ℝ) (ha : ‖a • (u-v)‖ ≤ 1) :
      (s u).HarmonicEstimate (s v) a B L J E (harmonicRateLimit B (C+d)) (cutoffRateLimit B J) := by
    have l := (est u hu v hv).2 a ha
    refine ⟨l,?_⟩
    intro b
    obtain ⟨i,k⟩ := (per u hu).harmonic_step (per v hv) rl.le pv bp l.1.1 ha b
    exact ⟨i,k,l.cut_step rl.le bp jp b⟩
  refine ⟨h _ ?_,h⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  by_cases eq : ‖u-v‖ = 0
  · simp [eq]
  · rw [inv_mul_cancel₀ eq]

theorem prescribed_harmonic_secants {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E U V : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 ≤ V ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      (∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨d,r,L,B,J,E,U,V,dp,rp,lp,bp,jp,ep,up,vp,f⟩ := prescribed_harmonic_secants_cover hc hC
  refine ⟨d,r,L,B,J,E,U,V,dp,rp,lp,bp,jp,ep,up,vp,?_⟩
  intro R hr p hp
  obtain ⟨σ,M,P,T,s,atlas,joint,_,_,reg,est⟩ := f R hr p hp
  exact ⟨σ,M,P,T,s,atlas,joint,reg,est⟩

end Ricci5.Kummer.Forms.IndependentMarking
