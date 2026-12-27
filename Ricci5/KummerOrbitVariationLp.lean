import Ricci5.KummerOrbitVariationFamily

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


variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {P : BackgroundScale} {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
  {S : Set Labels}

theorem BalanceFamily.site_variation (h : BalanceFamily M A P S)
    (b : ModeSite) (act : ∀ u ∈ S, b.active (M u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ∀ v : OrbitSeq, AllFrames v →
      ∀ y ∈ b.region, ‖b.correction v (b.coord y)‖^2 ≤ C * (M u).variationDensity v y := by
  obtain ⟨C,cp,bd⟩ := h.site_gap b act
  refine ⟨C,cp,?_⟩
  intro u hu v hv y hy
  let w := orbitDiff 0 v 0 v
  have hw : AllFrames w := fun F => ⟨_,orbitDiff_limit hv hv 0 0 F⟩
  have z : (M u).atlasLimit w y = 0 := by
    have e := tendsto_nhds_unique (hw ((M u).atlas.frame y)).limit
      (orbitDiff_limit hv hv 0 0 ((M u).atlas.frame y))
    simpa only [atlasLimit,zero_smul,sub_zero] using e
  have t := bd u hu u hu w v hw hv _ hy.2
  rw [b.point_coord hy,LimitGap,z,sub_zero,show b.correction w (b.coord y) = 0 by
    rw [show w = _ from rfl,b.correction_diff hv hv 0 0 hy.2,zero_smul,sub_zero],sub_zero] at t
  exact t

abbrev ModeSite.Ltwo (b : ModeSite) := Lp ChartTriple 2 (flatMeasure.restrict b.region)

def ModeSite.reads (b : ModeSite) (X : b.Ltwo) (v : OrbitSeq) : Prop :=
  (fun y => X y) =ᵐ[flatMeasure.restrict b.region] fun y => b.correction v (b.coord y)

theorem ModeSite.ltwo_norm (b : ModeSite) (X : b.Ltwo) :
    ‖X‖^2 = ∫ y in b.region, ‖X y‖^2 ∂flatMeasure := by
  have nn : 0 ≤ ∫ y in b.region, ‖X y‖^2 ∂flatMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_def,(Lp.memLp X).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [←Real.sqrt_eq_rpow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt nn]

theorem ModeSite.reads_diff (b : ModeSite) {X Y : b.Ltwo} {v w : OrbitSeq}
    (a : b.reads X v) (d : b.reads Y w) (hv : AllFrames v) (hw : AllFrames w) (c e : ℝ) :
    b.reads (c • X - e • Y) (orbitDiff c v e w) := by
  filter_upwards [a,d,Lp.coeFn_sub (c • X) (e • Y),Lp.coeFn_smul c X,Lp.coeFn_smul e Y,
    ae_restrict_mem b.open_region.measurableSet] with y ha hd hs hc he hy
  rw [hs,Pi.sub_apply,hc,he,Pi.smul_apply,Pi.smul_apply,ha,hd,b.correction_diff hv hw c e hy.2]


theorem ModeSite.exists_read (b : ModeSite) {v : OrbitSeq} {N : IndependentMarking}
    (cv : ContinuousOn (b.correction v) modeBall)
    (hi : Integrable (N.variationDensity v) flatMeasure) {C : ℝ}
    (bd : ∀ y ∈ b.region, ‖b.correction v (b.coord y)‖^2 ≤ C * N.variationDensity v y) :
    ∃ X : b.Ltwo, b.reads X v := by
  let _ := two_finite
  let f := fun y => b.correction v (b.coord y)
  have ct : ContinuousOn f b.region := fun y hy =>
    ((cv.continuousAt (isOpen_ball.mem_nhds hy.2)).comp (b.coord_continuous hy)).continuousWithinAt
  have hm : AEStronglyMeasurable f (flatMeasure.restrict b.region) :=
    ct.aestronglyMeasurable b.open_region.measurableSet
  have m : MemLp f 2 (flatMeasure.restrict b.region) := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    apply (hi.const_mul C).restrict.mono' (hm.norm.pow 2)
    filter_upwards [ae_restrict_mem b.open_region.measurableSet] with y hy
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact bd y hy
  exact ⟨_,m.coeFn_toLp⟩

theorem ModeSite.reads_bound (b : ModeSite) {X : b.Ltwo} {v : OrbitSeq} {N : IndependentMarking}
    (a : b.reads X v) (hi : Integrable (N.variationDensity v) flatMeasure)
    (nn : ∀ y, 0 ≤ N.variationDensity v y) {C : ℝ} (cp : 0 ≤ C)
    (bd : ∀ y ∈ b.region, ‖b.correction v (b.coord y)‖^2 ≤ C * N.variationDensity v y) :
    ‖X‖^2 ≤ C * ∫ y, N.variationDensity v y ∂flatMeasure := by
  rw [b.ltwo_norm,←integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s:=b.region) (hi.const_mul C)
    (Eventually.of_forall fun y => mul_nonneg cp (nn y)))
  apply integral_mono_ae ((Lp.memLp X).integrable_norm_pow (by norm_num)) (hi.const_mul C).restrict
  filter_upwards [a,ae_restrict_mem b.open_region.measurableSet] with y ha hy
  rw [ha]
  exact bd y hy

end Ricci5.Kummer.Forms.IndependentMarking
