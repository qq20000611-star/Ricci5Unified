import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitResponseSeed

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


def responseShell (k D R : ℝ) : Set Resolved :=
  capZone ∩ (fourth 0) ⁻¹' Icc (k*R^4) (D*R^4)

theorem responseShell_meas (k D R : ℝ) : MeasurableSet (responseShell k D R) :=
  capZone_open.measurableSet.inter ((fourth_continuous 0).measurable measurableSet_Icc)

theorem responseShell_volume (k : ℝ) {D R : ℝ} (dp : 0 < D) (rp : 0 < R) :
    flatMeasure.real (responseShell k D R) ≤
    (Fintype.card (Tip × Bool) : ℝ) * (8*unitMass*(D+1)^2) * R^4 := by
  let t := (D+1)*R^2
  have tp : 0 < t := by unfold t; positivity
  let i := fun z : Tip × Bool => ChartIndex.cap z.1 z.2
  let inst (z : Tip × Bool) : Nonempty (i z).domain :=
    ⟨(⟨0,by unfold affineDomain; core_bound⟩ : affineDomain)⟩
  let S := fun z => rect 0 2 t ∩ (i z).chart.target
  let U := fun z => (i z).chart.symm '' S z
  have sub : responseShell k D R ⊆ ⋃ z, U z := by
    intro y hy
    obtain ⟨b,s,p,eq,_,hp⟩ := capZone_short hy.1
    have hi : fourth 0 y ≤ D*R^4 := hy.2.2
    rw [←eq,fourth_chart] at hi
    have v : ‖p.val.2‖ ≤ radiusSq p.val := by
      unfold radiusSq CapMetric.weight
      exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (Complex.normSq_nonneg _))
    have h : radiusSq p.val < t := by
      have lt : D*R^4 < t^2 := by
        unfold t
        nlinarith only [mul_pos (show 0 < D^2+D+1 by positivity) (pow_pos rp 4)]
      nlinarith only [hi,lt,tp,radiusSq_nonneg p.val]
    apply mem_iUnion.mpr
    refine ⟨(b,s),p.val,⟨⟨mem_ball_zero_iff.mpr (hp.trans_lt (by norm_num)),
      mem_ball_zero_iff.mpr (v.trans_lt h)⟩,?_⟩,?_⟩
    · rw [ChartIndex.chart_target]; exact p.property
    · exact ((i (b,s)).chart_symm_param p).trans eq
  have bd (z) : flatMeasure.real (U z) ≤ 8*unitMass*(D+1)^2*R^4 := by
    have hs : MeasurableSet (S z) := (rect_meas _ _ _).inter (i z).chart.open_target.measurableSet
    have l : windowHaar.real (S z) ≤ unitMass*(2*t)^2 := by
      rw [←rect_mass 0 (by norm_num : (0:ℝ) < 2) tp]
      exact measureReal_mono inter_subset_left
        ((isBounded_ball.prod isBounded_ball).measure_lt_top.ne)
    have area : Complex.normSq (i z).areaCoefficient ≤ 1 := by
      rcases z with ⟨b,s⟩
      cases s <;> norm_num [i,ChartIndex.areaCoefficient,Complex.normSq_apply]
    unfold U Measure.real
    rw [flat_chart_measure _ hs inter_subset_right,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Complex.normSq_nonneg _)]
    norm_num
    apply (mul_le_mul (mul_le_mul_of_nonneg_left area (by norm_num : (0:ℝ) ≤ 2))
      l measureReal_nonneg (by norm_num)).trans_eq
    unfold t
    ring
  apply (measureReal_mono sub).trans
  apply (measureReal_iUnion_fintype_le U).trans
  exact (Finset.sum_le_sum (fun z _ => bd z)).trans_eq (by simp [mul_assoc])


theorem shell_row_weight {k D R : ℝ} (hp : 0 < k) (rp : 0 < R)
    {y : Resolved} (hy : y ∈ responseShell k D R) :
    criticalWeight (R^8) y ≤ k^(-(3/8):ℝ)*R^(-(3/2):ℝ) := by
  have lo : k*R^4 ≤ fourth (R^8) y := by
    have h : k*R^4 ≤ fourth 0 y := hy.2.1
    apply h.trans
    simp only [fourth,zero_pow (by decide : 4 ≠ 0),zero_add]
    exact le_add_of_nonneg_left (by positivity)
  rw [criticalWeight,radius_pow (pow_pos rp 8)]
  apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < k*R^4) lo
    (by norm_num : (-(3/2):ℝ)/4 ≤ 0)).trans_eq
  rw [Real.mul_rpow hp.le (by positivity),←Real.rpow_natCast_mul rp.le]
  norm_num

def shellSquare (k D R : ℝ) :=
  (responseShell k D R).indicator (fun _ => R^56)

theorem shellSquare_mass {k D : ℝ} (hp : 0 < k) (dp : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      Integrable (shellSquare k D R) flatMeasure ∧
      (∫ y, shellSquare k D R y ∂flatMeasure) ≤ C*R^60 ∧
      (∫ y, criticalWeight (R^8) y * shellSquare k D R y ∂flatMeasure) ≤
        k^(-(3/8):ℝ)*C*errorSize (R^8)^2 := by
  let C := (Fintype.card (Tip × Bool) : ℝ) * (8*unitMass*(D+1)^2)
  have um := unitMass_pos
  refine ⟨C,by unfold C; positivity,?_⟩
  intro R rp
  let S := responseShell k D R
  have hs := responseShell_meas k D R
  have hi : Integrable (shellSquare k D R) flatMeasure := (integrable_const _).indicator hs
  have base : (∫ y, shellSquare k D R y ∂flatMeasure) ≤ C*R^60 := by
    rw [shellSquare,integral_indicator hs,setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (responseShell_volume k dp rp)
      (pow_nonneg rp.le 56)).trans_eq (by unfold C; ring)
  refine ⟨hi,base,?_⟩
  let W := k^(-(3/8):ℝ)*R^(-(3/2):ℝ)
  have wc := criticalWeight_cont (pow_pos rp 8)
  obtain ⟨_,bc⟩ := isCompact_univ.exists_bound_of_continuousOn wc.continuousOn
  have wi := hi.bdd_mul wc.aestronglyMeasurable (ae_of_all _ fun y => bc y (mem_univ y))
  have m (y) : criticalWeight (R^8) y * shellSquare k D R y ≤ W * shellSquare k D R y := by
    by_cases h : y ∈ S
    · rw [shellSquare,indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (shell_row_weight hp rp h) (by positivity)
    · rw [shellSquare,indicator_of_notMem h,mul_zero,mul_zero]
  apply (integral_mono wi (hi.const_mul W) m).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left base (show 0 ≤ W by unfold W; positivity)).trans_eq
  have e : R^(-(3/2):ℝ)*R^60 = errorSize (R^8)^2 := by
    rw [errorSize,←Real.rpow_natCast_mul rp.le,←Real.rpow_mul_natCast rp.le,
      ←Real.rpow_add_natCast rp.ne']
    norm_num
  rw [←e]
  unfold W
  ring


theorem shell_envelope_mass {k D h J : ℝ} (kp : 0 < k) (dp : 0 < D)
    (hp : 0 < h) (jp : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ∈ Ioc (0:ℝ) 1,
      Integrable (fun y => 2*R^64 + shellSquare k D R y) flatMeasure ∧
      (∫ y, rowWeight J h R y * (2*R^64 + shellSquare k D R y) ∂flatMeasure) ≤
        C * errorSize (R^8)^2 := by
  obtain ⟨V,vp,shell⟩ := shellSquare_mass kp dp
  obtain ⟨B,bp,vol⟩ := critical_mass
  let U := k^(-(3/8):ℝ)*V
  have up : 0 ≤ U := by unfold U; positivity
  have jp' := one_pos.trans_le jp
  have cp := criticalRate_pos jp
  refine ⟨2*correctionBudget J h B (flatMeasure.real univ) +
    1*correctionBudget J h U V,by unfold correctionBudget; positivity,?_⟩
  intro R hr
  have rp := hr.1
  obtain ⟨fi,base,crit⟩ := shell R rp
  have wc := criticalWeight_cont (pow_pos rp 8)
  obtain ⟨_,bc⟩ := isCompact_univ.exists_bound_of_continuousOn wc.continuousOn
  have wi := fi.bdd_mul wc.aestronglyMeasurable (ae_of_all _ fun y => bc y (mem_univ y))
  have t := combine_row_mass (U:=U) (L:=V) rp hp jp fi
    (base.trans (by nlinarith only [mul_nonneg vp (pow_nonneg rp.le 60)])) wi crit
  have a : (∫ _ : Resolved, R^64 ∂flatMeasure) ≤ 4*(flatMeasure.real univ * R^60) := by
    rw [integral_const,smul_eq_mul]
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le hr.2
      (by decide : 60 ≤ 64)) (measureReal_nonneg (μ:=flatMeasure) (s:=univ))
    exact z.trans (by nlinarith only [show 0 ≤ flatMeasure.real univ * R^60 by positivity])
  have w : (∫ y, criticalWeight (R^8) y * R^64 ∂flatMeasure) ≤ B*errorSize (R^8)^2 := by
    rw [integral_mul_const]
    apply mul_le_mul (vol _ ⟨pow_pos rp _,pow_le_one₀ rp.le hr.2⟩) _ (by positivity) bp.le
    rw [errorSize,←Real.rpow_natCast_mul rp.le,←Real.rpow_mul_natCast rp.le,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge rp hr.2 (by norm_num)
  have ci : Integrable (criticalWeight (R^8)) flatMeasure :=
    wc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have q := combine_row_mass rp hp jp (integrable_const (R^64)) a (ci.mul_const _) w
  refine ⟨(integrable_const _).add fi,?_⟩
  simpa only [one_mul] using row_mass_add q.1 t.1 q.2 t.2 zero_le_one


theorem gram_envelope {k D h J : ℝ} (kp : 0 < k) (dp : 0 < D)
    (hp : 0 < h) (jp : 1 ≤ J) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ F : Resolved → Fin 3 → Period,
      (∀ y, ‖F y‖ ≤ B*R^32 + (responseShell k D R).indicator (fun _ => B*R^28) y) →
      ∃ f : Resolved → ℝ, (∀ y, ‖F y‖^2 ≤ f y) ∧ Integrable f flatMeasure ∧
        (∫ y, rowWeight J h R y * f y ∂flatMeasure) ≤ C * errorSize (R^8)^2 := by
  obtain ⟨V,vp,bd⟩ := shell_envelope_mass kp dp hp jp
  refine ⟨2*B^2*V,by positivity,?_⟩
  intro R hr F hF
  obtain ⟨fi,le⟩ := bd R hr
  refine ⟨fun y => (2*B^2)*(2*R^64 + shellSquare k D R y),?_,fi.const_mul _,?_⟩
  · intro y
    have e := pow_le_pow_left₀ (norm_nonneg _) (hF y) 2
    dsimp only [shellSquare]
    by_cases hy : y ∈ responseShell k D R
    · rw [indicator_of_mem hy] at e ⊢
      nlinarith only [e,sq_nonneg (B*R^32-B*R^28),sq_nonneg (B*R^32)]
    · rw [indicator_of_notMem hy] at e ⊢
      nlinarith only [e,sq_nonneg (B*R^32)]
  · simp only [mul_left_comm (rowWeight J h R _) (2*B^2),integral_const_mul]
    exact (mul_le_mul_of_nonneg_left le (show 0 ≤ 2*B^2 by positivity)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
