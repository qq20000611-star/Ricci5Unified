import Ricci5.KummerMarkLinear

/-! # A fixed-radius splice to flat physical coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.EHBolt
variable [FlatShape]

open Kummer.Radial (cutoff cutoff_inner cutoff_outer cutoff_nonneg cutoff_le_one)

def fraction (S : ℝ) (x : C2) := cutoff (flatNorm x / S)

def verticalMetric (S : ℝ) (v : Spin) (x : C2) : Tensor :=
  (1 - fraction S x) • euclid + fraction S x • marked v x

def connection (S : ℝ) (v : Spin) (x : C2) := fraction S x • Mark.outer v x

variable {S : ℝ}

theorem splice_inner (s : 0 < S) (d : flatNorm x ≤ S) (v : Spin) :
    verticalMetric S v x = marked v x ∧ connection S v x = Mark.outer v x := by
  have e : fraction S x = 1 := cutoff_inner ((div_le_one s).mpr d)
  simp [verticalMetric,connection,e]

theorem splice_outer (s : 0 < S) (d : 2*S ≤ flatNorm x) (v : Spin) :
    verticalMetric S v x = euclid ∧ connection S v x = 0 := by
  have e : fraction S x = 0 := cutoff_outer ((le_div_iff₀ s).mpr d)
  constructor
  · simp [verticalMetric,e]
  · rw [connection,e]
    apply ContinuousLinearMap.ext
    intro w
    exact zero_smul ℝ (Mark.outer v x w)

theorem vertical_symm (S : ℝ) (v : Spin) (x : C2) : Symm (verticalMetric S v x) := by
  intro i j
  simp only [verticalMetric,add_apply,smul_apply,euclid_symm i j,marked_symm v x i j]

theorem Band.vertical_positive (h : Band v) (d : 0 < flatNorm x) (S : ℝ) :
    Positive (verticalMetric S v x) := by
  intro j k
  have a : 0 ≤ fraction S x := cutoff_nonneg _
  have b : 0 ≤ 1 - fraction S x := sub_nonneg.mpr (cutoff_le_one _)
  have u := h.marked_positive d j k
  have l := flat_positive j k
  simp only [verticalMetric,add_apply,smul_apply,smul_eq_mul]
  rcases eq_or_lt_of_le a with e|e
  · simpa [←e] using l
  exact add_pos_of_nonneg_of_pos (mul_nonneg b l.le) (mul_pos e u)

theorem Band.splice_neg (h : Band v) (S : ℝ) (x : C2) :
    verticalMetric S v (-x) = verticalMetric S v x ∧
      connection S v (-x) = -connection S v x := by
  have e : Mark.outer v (-x) = -Mark.outer v x := by
    apply ContinuousLinearMap.ext
    intro w
    exact h.generator_neg w x
  simp [verticalMetric,connection,fraction,mass_neg,h.marked_neg,e]

end Ricci5.Mark
