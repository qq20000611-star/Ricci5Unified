import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitTailShell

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
local instance instTailWeightTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Hopf
attribute [local instance] ScaleChart.inst

def tipTail (b : Tip) (r : ℝ) : Set Resolved :=
  {y | gateRadius ≤ radius b (blowdown y) ∨ r^2 ≤ denominator b (blowdown y)}

theorem tipTail_meas (b : Tip) (r : ℝ) : MeasurableSet (tipTail b r) :=
  (isClosed_le continuous_const ((continuous_radius b).comp continuous_blowdown)).measurableSet.union
    (isClosed_le continuous_const ((continuous_denominator b).comp continuous_blowdown)).measurableSet

def tailMinor (a : ℝ) (y : Resolved) := (radiusAt a y ^ 2)⁻¹

theorem tailMinor_cont {a : ℝ} (ha : 0 < a) : Continuous (tailMinor a) := by
  have c : Continuous (radiusAt a) :=
    (fourth_continuous a).rpow_const (fun _ => Or.inr (by norm_num))
  exact (c.pow 2).inv₀ fun y => (pow_pos (ha.trans_le (radius_lower ha y)) 2).ne'

theorem tailMinor_integral :
    ∃ J : ℝ, 0 < J ∧ ∀ a ∈ Ioc (0:ℝ) 1, (∫ y, tailMinor a y ∂flatMeasure) ≤ J := by
  obtain ⟨J,jp,get⟩ := uniform_moment_bound (β:=2) (by norm_num) (by norm_num)
  refine ⟨J,jp,?_⟩
  intro a ha
  let F : Resolved → Period := fun y _ => tailMinor a y
  have b : ∀ y, ‖F y‖ ≤ 1 * radiusAt a y ^ (-(2:ℝ)) := by
    intro y
    rw [one_mul,Real.rpow_neg (ha.1.trans_le (radius_lower ha.1 y)).le,Real.rpow_two]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (Real.norm_of_nonneg (show 0 ≤ tailMinor a y by unfold tailMinor;positivity)).le
  have hi (i : Fin 3) : AEStronglyMeasurable (fun y => F y i) flatMeasure :=
    (tailMinor_cont ha.1).aestronglyMeasurable
  have bd := (norm_le_pi_norm (moment F) 0).trans (get a ha 1 zero_le_one F hi b).2
  rw [one_mul] at bd
  exact (le_abs_self _).trans bd

variable {d D : ℝ}

theorem ScaleChart.site_zero (z : ScaleChart d D) : z.site.point 0 = z.y := by
  change z.i.chart.symm (zoom z.o z.r z.t 0) = _
  simpa [zoom] using z.eq

theorem ScaleChart.cap_tail (z : ScaleChart d D) (b : Tip) {r : ℝ} (hy : z.y ∈ tipTail b r)
    (hc : z.y ∈ capZone) (hne : ¬∃ i j, z.i = ChartIndex.cap i j ∧ i ≠ b) :
    z.y ∈ tailCap r := by
  rcases z with ⟨M,P,σ,A,h,det,hn,a,ha,strip,y,i,inst,o,l,t,eq,rp,tp,dom,geom⟩
  change y ∈ tipTail b r at hy
  change y ∈ capZone at hc
  change ¬∃ i' j, i = ChartIndex.cap i' j ∧ i' ≠ b at hne
  change y ∈ tailCap r
  cases i with
  | window w => exact (geom.1 hc).elim
  | cap c j =>
    have cb : c = b := by_contra fun ne => hne ⟨c,j,rfl,ne⟩
    subst c
    obtain ⟨_,_,hs,_,_⟩ := geom
    let p : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have ep : chartParam b j p = y :=
      ((ChartIndex.cap b j).chart_symm_param p).symm.trans eq
    refine ⟨hc,?_⟩
    change r^4 ≤ fourth 0 y
    rw [←ep] at hy ⊢
    have l : r^2 ≤ radiusSq p.val :=
      (hy.resolve_left (not_le.mpr (param_mem b j p).1)).trans_eq (cap_radius_data b j p).2
    rw [fourth_chart,zero_pow (by decide : 4 ≠ 0),zero_add,show r^4 = (r^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) l 2


def tailEnvelope (L a r : ℝ) (y : Resolved) :=
  (tailCap r).indicator (tailKernel a) y + L * tailMinor a y

theorem tailEnvelope_nonneg {L : ℝ} (hl : 0 ≤ L) (a r : ℝ) (y : Resolved) :
    0 ≤ tailEnvelope L a r y :=
  add_nonneg (indicator_nonneg (fun z _ => tailKernel_nonneg a z) y)
    (mul_nonneg hl (by unfold tailMinor; positivity))

theorem tailEnvelope_bound (d D : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ScaleChart d D, z.a ≤ 1 → ∀ b r, z.y ∈ tipTail b r →
      radiusAt z.a z.y ^ 2 * normalWeight z b ^ 2 ≤ z.a^4 * tailEnvelope L z.a r z.y := by
  obtain ⟨l,_,lp,_,low⟩ := outer_fourth_bounds (show 0 < fixedS by unfold fixedS; core_bound)
  let L := max 1 l⁻¹
  have ll : 1 ≤ L := le_max_left _ _
  refine ⟨L,zero_le_one.trans ll,?_⟩
  intro z ha b r hy
  have sp := z.ha.trans_le (radius_lower z.ha z.y)
  have nn : 0 ≤ tailMinor z.a z.y := by unfold tailMinor;positivity
  have mi : L * tailMinor z.a z.y ≤ tailEnvelope L z.a r z.y :=
    le_add_of_nonneg_left (indicator_nonneg (fun x _ => tailKernel_nonneg _ x) _)
  unfold normalWeight
  split
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left nn ll).trans mi) (pow_nonneg z.ha.le 4))
    unfold tailMinor
    exact le_of_eq (by field_simp)
  next hne =>
    have e : radiusAt z.a z.y ^ 2 * (z.a ^ 2 / radiusAt z.a z.y ^ 4) ^ 2 =
        z.a^4 * tailKernel z.a z.y := by unfold tailKernel; field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hc : z.y ∈ capZone
    · rw [tailEnvelope,indicator_of_mem (z.cap_tail b hy hc hne)]
      exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans ll) nn)
    apply le_trans _ mi
    have lo : l ≤ radiusAt z.a z.y ^ 4 := by
      rw [tail_radius_four z.ha]
      exact (low z.ha.le ha _ (far_active hc)).1
    have inv := (one_div_le_one_div_of_le lp lo)
    rw [one_div,one_div] at inv
    apply le_trans _ (mul_le_mul_of_nonneg_right (inv.trans (le_max_right 1 _)) nn)
    unfold tailMinor tailKernel
    exact le_of_eq (by field_simp)

theorem tailEnvelope_integral {L : ℝ} (hl : 0 ≤ L) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ r : ℝ, 0 < r →
      Integrable (tailEnvelope L a r) flatMeasure ∧
      (∫ y, tailEnvelope L a r y ∂flatMeasure) ≤ J * (1/r^2 + 1) := by
  obtain ⟨C,cp,b⟩ := tail_shell_integral
  obtain ⟨D,dp,c⟩ := tailMinor_integral
  refine ⟨max C (L*D),le_max_of_le_left cp,?_⟩
  intro a ha r hp
  have i := (tailKernel_integrable ha.1).indicator (tailCap_meas r)
  have j := ((tailMinor_cont ha.1).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)).const_mul L
  refine ⟨i.add j,?_⟩
  unfold tailEnvelope
  rw [integral_add i j,integral_indicator (tailCap_meas _),integral_const_mul,
    mul_add,mul_one,←mul_div_assoc,mul_one]
  exact add_le_add ((b a r ha.1 hp).trans (div_le_div_of_nonneg_right
    (le_max_left _ _) (sq_nonneg _))) ((mul_le_mul_of_nonneg_left (c a ha) hl).trans (le_max_right _ _))

end Ricci5.Kummer.Forms.IndependentMarking
