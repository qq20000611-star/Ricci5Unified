import Ricci5.KummerA5Duhamel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries

/-! # An integrable majorant on the full spatial lift of an L¹ periodic source -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def cell (p : Params) := p.I ×ˢ Icc (-Real.pi) Real.pi
def mass₁ (p : Params) (f : Fn) := ∫ x in cell p, |f x|

/-- The measurable representative matters only for the integrals. No global
boundedness or continuity is imposed. -/
structure Data₁ (p : Params) (f : Fn) : Prop where
  meas : Measurable f
  circ : periodic p f
  int : IntegrableOn f (cell p)

def period := 2*Real.pi
theorem period_pos : 0 < period := by unfold period; positivity
def tile (k : ℤ) := {x : Point | toIcoDiv period_pos (-Real.pi) x.2 = k}
def offset (k : ℤ) : Point := (0,k • period)
def pay (k : ℤ) : ℝ := 1 / |(k:ℝ)+1/2|^2

theorem pay_nonneg (k : ℤ) : 0 ≤ pay k := by unfold pay; positivity
theorem pay_sum : Summable pay := by
  simpa only [Real.rpow_two,pay] using!
    (Real.summable_one_div_int_add_rpow (1/2) 2).2 (by norm_num)

theorem tile_meas (k : ℤ) : MeasurableSet (tile k) := by
  simp only [tile,toIcoDiv_eq_iff]
  exact (measurable_snd.sub measurable_const) measurableSet_Ico
theorem tile_disj : Pairwise (Function.onFun Disjoint tile) :=
  fun _ _ e => disjoint_left.mpr fun _ a b => e (Eq.trans (Eq.symm a) b)
theorem tile_full : (⋃ i, tile i) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨toIcoDiv period_pos (-Real.pi) x.2,rfl⟩

variable {k : ℤ} {x : Point} {p : Params} {f : Fn}

theorem tile_range (a : x ∈ tile k) : |x.2 - k • period| ≤ Real.pi := by
  have b := (toIcoDiv_eq_iff period_pos).mp a
  rw [show -Real.pi+period = Real.pi by unfold period; ring] at b
  exact abs_le.mpr ⟨b.1,b.2.le⟩

theorem pay_le (a : x ∈ tile k) : 1 / (1 + |x.2|)^2 ≤ pay k := by
  have t := tile_range a
  have j : |(k:ℝ)| * (2*Real.pi) ≤ |x.2| + Real.pi := by
    change |(k:ℝ)| * period ≤ _
    rw [←abs_of_pos period_pos,←abs_mul,←zsmul_eq_mul]
    simpa only [sub_sub_cancel] using! (abs_sub _ _).trans (add_le_add
      (le_refl |x.2|) t)
  have d : |(k:ℝ)+1/2| ≤ 1 + |x.2| := by
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    apply le_of_mul_le_mul_left _ period_pos
    unfold period
    nlinarith [Real.pi_gt_three,abs_nonneg x.2]
  have l : 0 < |(k:ℝ)+1/2| := by
    rcases lt_or_ge k 0 with g|g
    · have q : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_neg (by linarith : (k:ℝ)+1/2 < 0)]; linarith
    have q : (0:ℝ) ≤ k := by exact_mod_cast g
    rw [abs_of_pos (by linarith : 0 < (k:ℝ)+1/2)]; linarith
  exact one_div_le_one_div_of_le (sq_pos_of_pos l) (pow_le_pow_left₀ l.le d _)

def flat (p : Params) (f : Fn) (x : Point) := |p.strip.indicator f x| / (1+|x.2|)^2
def slice (p : Params) (f : Fn) := (cell p).indicator (fun x => |f x|)

theorem cell_meas (p : Params) : MeasurableSet (cell p) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem Data₁.major (a : Data₁ p f) (h : x ∈ tile k) :
    flat p f x ≤ pay k * slice p f (x-offset k) := by
  by_cases s : x ∈ p.strip
  · have l : x-offset k ∈ cell p := by
      refine ⟨?_,abs_le.mp (tile_range h)⟩
      simpa only [offset,Prod.fst_sub,sub_zero] using! (show x.1 ∈ p.I from s)
    have e : f (x-offset k) = f x := by
      change f (x.1-0,x.2-k • period) = f x
      simpa only [period,sub_zero,Prod.mk.eta,sub_add_cancel]
        using! ((a.circ _ s).zsmul k (x.2-k • period)).symm
    rw [flat,indicator_of_mem s,slice,indicator_of_mem l,e,div_eq_inv_mul,←one_div]
    exact mul_le_mul_of_nonneg_right (pay_le h) (abs_nonneg _)
  rw [flat,indicator_of_notMem s,abs_zero,zero_div]
  exact mul_nonneg (pay_nonneg _) (indicator_nonneg (fun _ _ => abs_nonneg _) _)

end Ricci5.Kummer.Terminal
