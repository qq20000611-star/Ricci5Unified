import Ricci5.KummerOutsideDisjoint

/-! # The finite-rank feedback has no exterior tail beyond six bolt scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
open Outer (aligned angles drive pulse)
variable {α c : ℝ} {n : ℕ}

variable {v₀ : Modes n}

open Kummer.CanonicalForm Kummer.CapMetric CapWrite
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)

theorem flat_read (h : project x ∈ A.chart.source) :
    A.index.flat (A.plane (project x).1) = quotientPoint (foot x) := by
  have e := ((A.source _).mp h).1
  obtain ⟨q,rfl'⟩ := @ChartIndex.source_rep _ A.index A.avail _ e
  have j := congrArg blowdown rfl'
  rw [ChartIndex.blowdown_param] at j
  have l : A.plane (project x).1 = q.val := by
    rw [←rfl']; exact @ChartIndex.chart_param _ A.index A.avail q
  rw [l]
  exact j

theorem silent {v : Spin} (b : Mark.Band v) (h : project x ∈ A.chart.source)
    (e : 6 * Mark.scale v ≤ ρ x) (H : Tip → Spin) :
    localPart v H A.index (A.plane (project x).1) = 0 := by
  have a := flat_read h
  cases d : A.index with
  | window p => rfl
  | cap p side =>
    rw [d] at a
    have l := (rho_flat p side a.symm).1
    apply CapWrite.outside b
    rw [←b.sq]
    have q := pow_le_pow_left₀ (mul_pos (by norm_num : (0:ℝ)<6) b.scale_pos).le (e.trans l) 2
    rw [Real.sq_sqrt (radiusSq_nonneg _)] at q
    nlinarith

theorem no_feedback {f : BaseMetric.Path} {S : ℝ} (c : Collar.Fits S)
    (b : Mark.Band (f t (project x).2)) (e : 6 * Mark.scale (f t (project x).2) ≤ ρ x)
    (H : Tip → BaseMetric.Path) : send c f H (t,project x) = 0 := by
  let A := (BaseMetric.exists_good c (project x)).choose
  have m : project x ∈ A.chart.source := (BaseMetric.exists_good c _).choose_spec.1
  change injection c (f t (project x).2) (project x) _ = _
  rw [injection_eq]
  change (A.pick _).symm (embed (localPart _ _ A.index (A.plane (project x).1))) = _
  rw [silent b m e,map_zero,map_zero]

end Ricci5.Outside
