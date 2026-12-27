import Ricci5.KummerA6Frozen
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Interior smooth time ramps of total variation one -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Time
open Sewing
open scoped ContDiff
variable {a b x y l r t ε : ℝ} {f g v : ℝ → ℝ}

structure Ramp (a b l r : ℝ) : Prop where
  lo : a < l
  gap : l < r
  hi : r < b

def rise (l r t : ℝ) := Real.smoothTransition ((t-l)/(r-l))

theorem smooth (l r : ℝ) : ContDiff ℝ ∞ (rise l r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem Ramp.first (h : Ramp a b l r) (ht : t ≤ l) : rise l r t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h.gap.le))

theorem Ramp.last (h : Ramp a b l r) (ht : r ≤ t) : rise l r t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h.gap)).mpr
    (by simpa using sub_le_sub_right ht l))

theorem Ramp.weight (h : Ramp a b l r) (t : ℝ) : 0 ≤ deriv (rise l r) t := by
  have w : Monotone (rise l r) := fun _ _ u =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right u _) (sub_nonneg.mpr h.gap.le))
  exact w.deriv_nonneg

theorem Ramp.support (h : Ramp a b l r) (ht : t ∉ Icc l r) :
    deriv (rise l r) t = 0 := by
  rcases lt_or_ge t l with i|i
  · have v : rise l r =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds i).mono fun _ j => h.first (le_of_lt j)
    exact v.deriv_eq.trans (deriv_const _ _)
  have p : r < t := lt_of_not_ge fun e => ht ⟨i,e⟩
  have v : rise l r =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds p).mono fun _ j => h.last (le_of_lt j)
  exact v.deriv_eq.trans (deriv_const _ _)

theorem Ramp.mass (h : Ramp a b l r) :
    (∫ t in a..b, deriv (rise l r) t) = 1 := by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (smooth l r).differentiable (by simp) t)
    (((smooth l r).continuous_deriv (by simp)).intervalIntegrable _ _),
    h.last h.hi.le,h.first h.lo.le,sub_zero]

theorem near (i : a < b) (k : x ∈ Icc a b) (c : ContinuousOn f (Icc a b))
    (e : 0 < ε) : ∃ l r, Ramp a b l r ∧ ∀ t ∈ Icc l r, dist (f t) (f x) < ε := by
  obtain ⟨δ,p,m⟩ := Metric.continuousWithinAt_iff.mp (c x k) ε e
  let u := max a (x-δ)
  let w := min b (x+δ)
  have g : u < w := by
    unfold u w
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨i,by linarith [k.1]⟩,by constructor <;> linarith [k.2]⟩
  let l := (2*u+w)/3
  let r := (u+2*w)/3
  have d : u < l := by unfold l; linarith
  have z : r < w := by unfold r; linarith
  have q := max_lt_iff.mp d
  have j := lt_min_iff.mp z
  refine ⟨l,r,⟨q.1,by unfold l r; linarith,j.1⟩,?_⟩
  intro t ht
  apply m ⟨q.1.le.trans ht.1,ht.2.trans j.1.le⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [q.2,j.2,ht.1,ht.2]

end Time

end Ricci5.A6
