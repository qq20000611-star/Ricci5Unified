import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCriticalTotal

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


open Hopf

theorem capZone_short {y : Resolved} (hy : y ∈ capZone) :
    ∃ (b : Tip) (side : Bool) (p : affineDomain), chartParam b side p = y ∧
      radiusSq p.val < (3*coreRadius/4)^2 ∧ ‖p.val.1‖ ≤ 1 := by
  obtain ⟨b,hb⟩ := mem_iUnion.mp hy
  have den : denominator b (blowdown y) < (3*coreRadius/4)^2 := hb.2
  obtain ⟨s,e⟩ : ∃ s : Bool, 0 ≤ orient s (Kummer.direction b y) 0 := by
    rcases le_total 0 (Kummer.direction b y 0) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,neg_nonneg.mpr h⟩
  have hs : y ∈ chartSet b s :=
    ⟨hb.1.trans (by core_bound),den.trans (by core_bound),by linarith⟩
  let p := affineChart b s ⟨y,hs⟩
  have eq : chartParam b s p = y :=
    congrArg Subtype.val ((affineChart b s).left_inv ⟨y,hs⟩)
  refine ⟨b,s,p,eq,?_,?_⟩
  · rw [←(cap_radius_data b s p).2,eq]
    exact den
  · rw [←eq] at e
    change 0 ≤ orient s (if b=b then orient s (fromSlope p.val.1) else 0) 0 at e
    rw [ite_eq_left rfl,orient_twice] at e
    have ef := north_factor p.val.1
    have le : 1 ≤ 2/(1+Complex.normSq p.val.1) := by rw [←ef];linarith
    have pos := Complex.normSq_nonneg p.val.1
    have c := (le_div_iff₀ (by positivity : 0 < 1+Complex.normSq p.val.1)).mp le
    rw [Complex.normSq_eq_norm_sq] at c
    nlinarith

theorem chart_radius_four {a : ℝ} (ha : 0 < a) (b : Tip) (s : Bool) (p : affineDomain) :
    radiusAt a (chartParam b s p)^4 = a^4 + radiusSq p.val^2 := by
  rw [radiusAt,←Real.rpow_mul_natCast (fourth_pos ha _).le,fourth_chart]
  norm_num

theorem cap_radius_bounds {a : ℝ} (ha : 0 < a) (b : Tip) (s : Bool) (p : affineDomain) :
    let ρ := radiusAt a (chartParam b s p)
    radiusSq p.val ≤ ρ^2 ∧ ‖p.val.2‖ ≤ ρ^2 ∧ ρ^2 ≤ a^2 + radiusSq p.val := by
  intro ρ
  have eq : ρ^4 = _ := chart_radius_four ha b s p
  have hw : ‖p.val.2‖ ≤ radiusSq p.val := by
    unfold radiusSq CapMetric.weight
    nlinarith only [mul_nonneg (norm_nonneg p.val.2) (Complex.normSq_nonneg p.val.1)]
  have nn := (norm_nonneg _).trans hw
  have h : radiusSq p.val ≤ ρ^2 := by nlinarith only [eq,pow_nonneg ha.le 4,sq_nonneg ρ,nn]
  refine ⟨h,hw.trans h,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [eq,mul_nonneg (sq_nonneg a) nn]

theorem cap_zoom_radius {a : ℝ} (_ha : 0 < a) (b : Tip) (s : Bool) (p : affineDomain)
    (hp : ‖p.val.1‖ ≤ 1) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) (1/64))
    {x : C2} (hx : x ∈ closedBall (0:C2) 2) :
    let ρ := radiusAt a (chartParam b s p)
    let z := zoom p.val θ (θ*ρ^2) x
    radiusSq z ≤ (9/8)*radiusSq p.val + 3/32*ρ^2 := by
  intro ρ z
  have d := mem_closedBall_zero_iff.mp hx
  have x1 : ‖x.1‖ ≤ 2 := (norm_fst_le x).trans d
  have x2 : ‖x.2‖ ≤ 2 := (norm_snd_le x).trans d
  have hp' := ht.1
  have f : ‖z.1‖ ≤ ‖p.val.1‖ + 1/32 := by
    change ‖p.val.1 + θ • x.1‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp']
    linarith only [mul_le_mul ht.2 x1 (norm_nonneg _) (by norm_num)]
  have g : ‖z.2‖ ≤ ‖p.val.2‖ + ρ^2/32 := by
    change ‖p.val.2 + (θ*ρ^2) • x.2‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul ht.2 x2 (norm_nonneg _) (by norm_num)) (sq_nonneg ρ)]
  have h : CapMetric.weight z.1 ≤ 9/8 * CapMetric.weight p.val.1 := by
    simp only [CapMetric.weight,Complex.normSq_eq_norm_sq]
    nlinarith only [hp,pow_le_pow_left₀ (norm_nonneg _) f 2,sq_nonneg ‖p.val.1‖]
  have k : CapMetric.weight z.1 ≤ 3 := by
    rw [CapMetric.weight,Complex.normSq_eq_norm_sq]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (f.trans (add_le_add hp le_rfl)) 2]
  unfold radiusSq
  linarith only [mul_le_mul_of_nonneg_right g (weight_pos z.1).le,
    mul_le_mul_of_nonneg_left h (norm_nonneg p.val.2),mul_le_mul_of_nonneg_left k (sq_nonneg ρ)]

end Ricci5.Kummer.Forms.IndependentMarking
