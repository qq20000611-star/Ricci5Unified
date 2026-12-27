import Ricci5.KummerResolvedSymmetry
import Ricci5.HopfAffineCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A local affine chart is described by its slope s and its squared normal
coordinate k. Its map to the flat quotient is continuous across k=0 because
complex squaring is an open quotient map and the two square roots differ by sign. -/
noncomputable section
open Set Function Metric MeasureTheory
namespace Ricci5.Kummer
open Hopf

def flatPoint (b : Tip) (x : Source) := quotientPoint (halfPeriod b+wrap x)
@[fun_prop] theorem continuous_flatPoint (b : Tip) : Continuous (flatPoint b) :=
  continuous_quotient_mk'.comp (continuous_const.add continuous_wrap)
theorem flatPoint_neg (b : Tip) (x : Source) : flatPoint b (-x) = flatPoint b x := by
  apply Quotient.sound
  exact Or.inr (by rw [wrap_neg,neg_add,neg_halfPeriod])
theorem half_center (b : Tip) (x : Torus) : halfPeriod b+(halfPeriod b+x)=x := by
  rw [←add_assoc,←map_add,tip_double,map_zero,zero_add]

def orderedPair (south : Bool) (z w : ℂ) : Source := if south then pair w z else pair z w
def leadingCoord (south : Bool) (x : Source) := if south then second x else first x
def otherCoord (south : Bool) (x : Source) := if south then first x else second x
def orient (south : Bool) (v : Ray) := if south then swapRay v else v
theorem ordered_coords (s : Bool) (x : Source) : orderedPair s (leadingCoord s x) (otherCoord s x)=x := by
  cases s <;> exact pair_first_second x
theorem leading_ordered (s : Bool) (z w : ℂ) : leadingCoord s (orderedPair s z w)=z := by cases s <;> rfl
theorem orient_twice (s : Bool) (v : Ray) : orient s (orient s v)=v := by cases s; rfl; exact swapRay_swap _
theorem orient_size (s : Bool) (v : Ray) : size (orient s v)=size v := by cases s; rfl; exact size_swapRay _
theorem orient_smul (s : Bool) (c : ℝ) (v : Ray) : orient s (c • v)=c • orient s v := by
  cases s; rfl; exact swapRay_smul _ _
theorem orient_vector (s : Bool) (z w : ℂ) : vector (orderedPair s z w)=orient s (vector (pair z w)) := by
  cases s; rfl; exact vector_swap _ _
theorem ordered_mass (s : Bool) (z w : ℂ) : mass (orderedPair s z w)=mass (pair z w) := by
  cases s
  · rfl
  · change mass (pair w z)=_; rw [mass_pair,mass_pair,add_comm]
theorem ordered_neg (s : Bool) (z w : ℂ) : orderedPair s (-z) (-w) = -orderedPair s z w := by
  cases s <;> ext i <;> fin_cases i <;> rfl
@[fun_prop] theorem continuous_ordered (s : Bool) : Continuous (fun p : ℂ × ℂ => orderedPair s p.1 p.2) := by
  cases s
  · exact continuous_pair
  · exact continuous_pair.comp (continuous_snd.prodMk continuous_fst)
@[fun_prop] theorem continuous_leadingCoord (s : Bool) : Continuous (leadingCoord s) := by
  cases s; exact continuous_first; exact continuous_second
@[fun_prop] theorem continuous_orient (s : Bool) : Continuous (orient s) := by
  cases s
  · exact continuous_id
  · change Continuous swapRay
    apply continuous_pi
    intro i
    fin_cases i <;> simp [swapRay] <;> fun_prop

def root (k : ℂ) : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq k zero_lt_two)
theorem root_sq (k : ℂ) : root k^2=k := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq k zero_lt_two)

theorem square_open_quotient : IsOpenQuotientMap (fun z : ℂ => z^2) := by
  refine ⟨fun z => IsAlgClosed.exists_pow_nat_eq z zero_lt_two,continuous_id.pow 2,?_⟩
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => z^2) univ := fun z _ => analyticAt_id.pow 2
  rcases ha.is_constant_or_isOpen isPreconnected_univ with ⟨v,hv⟩|ho
  · have h := (hv 0 (mem_univ _)).trans (hv 1 (mem_univ _)).symm
    norm_num at h
  · exact fun s hs => ho s (subset_univ _) hs

def flatParam (b : Tip) (side : Bool) (p : ℂ × ℂ) : FlatQuotient :=
  flatPoint b (orderedPair side (root p.2) (p.1*root p.2))

theorem flatParam_sq (b : Tip) (side : Bool) (s z : ℂ) :
    flatParam b side (s,z^2) = flatPoint b (orderedPair side z (s*z)) := by
  unfold flatParam
  change flatPoint b (orderedPair side (root (z^2)) (s*root (z^2)))=_
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (z^2)) with h|h
  · rw [h]
  · rw [h,mul_neg,ordered_neg,flatPoint_neg]

@[fun_prop] theorem continuous_flatParam (b : Tip) (side : Bool) : Continuous (flatParam b side) := by
  have hq := (IsOpenQuotientMap.id (X := ℂ)).prodMap square_open_quotient
  apply hq.isQuotientMap.continuous_iff.mpr
  have eq : flatParam b side ∘ Prod.map id (fun z : ℂ => z^2) =
      (fun p : ℂ × ℂ => flatPoint b (orderedPair side p.2 (p.1*p.2))) := funext fun p => flatParam_sq b side p.1 p.2
  rw [eq]
  exact (continuous_flatPoint b).comp ((continuous_ordered side).comp (continuous_snd.prodMk (continuous_fst.mul continuous_snd)))

def affineDomain : Set (ℂ × ℂ) := {p | ‖p.2‖*(1+Complex.normSq p.1) < coreRadius^2}
theorem affineDomain_open : IsOpen affineDomain := isOpen_lt (by fun_prop) continuous_const
def linePoint (side : Bool) (p : ℂ × ℂ) := orderedPair side (root p.2) (p.1*root p.2)
theorem line_mass (side : Bool) (p : ℂ × ℂ) : mass (linePoint side p)=‖p.2‖*(1+Complex.normSq p.1) := by
  rw [linePoint,ordered_mass,mass_pair,Complex.normSq_mul]
  have hr : Complex.normSq (root p.2)=‖p.2‖ := by
    rw [Complex.normSq_eq_norm_sq,←norm_pow,root_sq]
  rw [hr]; ring
theorem line_vector (side : Bool) (p : ℂ × ℂ) :
    vector (linePoint side p) = mass (linePoint side p) • orient side (fromSlope p.1) := by
  unfold linePoint
  rw [orient_vector,vector_on_line,orient_smul,ordered_mass]

theorem small_coordinates {x : Source} (hm : mass x<coreRadius^2) :
    ‖wrap x‖ < gateRadius ∧ centered (wrap x)=x := by
  have h : ‖x‖ < coreRadius := (pi_norm_lt_iff coreRadius_pos).mpr fun i => by
    simpa only [Real.norm_eq_abs, abs_of_pos coreRadius_pos] using
      sq_lt_sq.mp ((component_le_mass x i).trans_lt hm)
  exact ⟨wrap_bound_core h,centered_small ((basis_small h.le).trans gate_le_quarter)⟩

theorem core_data (b : Tip) {x : Source} (hm : mass x<coreRadius^2) :
    radius b (flatPoint b x)<gateRadius ∧ weight b (flatPoint b x)=1 ∧
    denominator b (flatPoint b x)=mass x ∧ numerator b (flatPoint b x)=vector x := by
  obtain ⟨hr,hc⟩ := small_coordinates hm
  change ‖halfPeriod b+(halfPeriod b+wrap x)‖<_ ∧ cut ‖halfPeriod b+(halfPeriod b+wrap x)‖=1 ∧
    denomAt (halfPeriod b+(halfPeriod b+wrap x))=_ ∧ vector (centered (halfPeriod b+(halfPeriod b+wrap x)))=_
  rw [half_center,hc]
  exact ⟨hr,cut_one hr.le,by rw [denomAt,hc,max_eq_left (sub_nonpos.mpr (hr.le.trans gate_le_eighth)),add_zero],rfl⟩

def chartParam (b : Tip) (side : Bool) (p : affineDomain) : Resolved :=
  ⟨(flatParam b side p.1,fun c => if c=b then orient side (fromSlope p.1.1) else 0),by
    have hm : mass (linePoint side p.1)<coreRadius^2 := (line_mass _ _).trans_lt p.property
    obtain ⟨hr,hw,hd,hv⟩ := core_data b hm
    intro c
    change size (if c=b then _ else 0) = weight c (flatPoint b (linePoint side p.1))^2 ∧
      denominator c (flatPoint b (linePoint side p.1)) • (if c=b then _ else 0) =
        weight c (flatPoint b (linePoint side p.1)) • numerator c (flatPoint b (linePoint side p.1))
    by_cases e : c=b
    · subst c
      rw [if_pos rfl,orient_size,size_fromSlope,hw,one_pow,hd,hv,one_smul,line_vector]
      exact ⟨rfl,rfl⟩
    · have hcb : flatPoint b (linePoint side p.1) ∉ tipBall c := fun hc =>
        disjoint_left.mp (quotient_balls_disjoint e) hc ((mem_tipBall_iff b _).mpr (hr.trans_le gate_le_quarter))
      have hz := weight_off_ball hcb
      simp [e,hz, size]⟩

@[fun_prop] theorem continuous_chartParam (b : Tip) (side : Bool) : Continuous (chartParam b side) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk ((continuous_flatParam b side).comp continuous_subtype_val)
  apply continuous_pi
  intro c
  change Continuous fun p : affineDomain => if c=b then orient side (fromSlope p.1.1) else 0
  split_ifs <;> fun_prop
end Ricci5.Kummer
