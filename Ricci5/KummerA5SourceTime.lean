import Ricci5.KummerA5GlobalGaussian
import Ricci5.KummerA5Fold

/-! # Source time and displacement as physical coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

def prior (p : Params) (u : Point) := Ico p.t₀ u.1
def lineSource (p : Params) (f : Fn) (u : Point) (j : ℕ) : Fn :=
  fun v => iteratedDeriv j (gaussian p.a (u.1-v.1)) (u.2-v.2) * f v

theorem source_indicator (p : Params) (f : Fn) (u : Point) (j : ℕ) (v : Point) :
    (prior p u ×ˢ univ).indicator (lineSource p f u j) v =
      (past p u ×ˢ univ).indicator (joint p f u j) (u-v) := by
  have e : u-v ∈ past p u ×ˢ univ ↔ v ∈ prior p u ×ˢ univ := by
    simp only [prior,past,mem_prod,Prod.fst_sub,mem_univ,and_true,mem_Ico,mem_Ioc]
    constructor <;> intro b <;> constructor <;> linarith [b.1,b.2]
  by_cases h : v ∈ prior p u ×ˢ univ
  · rw [indicator_of_mem h,indicator_of_mem (e.mpr h)]
    simp only [lineSource,joint,integrand,Prod.fst_sub,Prod.snd_sub,sub_sub_cancel,Prod.mk.eta]
  rw [indicator_of_notMem h,indicator_of_notMem (mt e.mp h)]

theorem AbsoluteJet.source {p : Params} {f : Fn} {u : Point} {j : ℕ}
    (a : AbsoluteJet p f u j) :
    IntegrableOn (lineSource p f u j) (prior p u ×ˢ univ) ∧
      flow p f j u = ∫ v in prior p u ×ˢ univ, lineSource p f u j v := by
  have q := (integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mpr a.integrable
  have m : MeasurableSet (prior p u ×ˢ (univ : Set ℝ)) := measurableSet_Ico.prod MeasurableSet.univ
  constructor
  · rw [←integrable_indicator_iff m,funext (source_indicator p f u j)]
    exact q.comp_sub_left u
  rw [←integral_indicator m,funext (source_indicator p f u j),integral_sub_left_eq_self,past,
    integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  exact a.integral

end Ricci5.Kummer.Terminal
