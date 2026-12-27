import Ricci5.KummerA3LogScale

/-! # First crossing excludes collapse of the slow length inside a small box -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace LogScale
variable {f ℓ : ℝ → ℝ} {C b q : ℝ}

theorem Path.length (d : Path ℓ ℓ C b) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hq : b / ℓ 0 ≤ q) (small : rate C (2*q) < Real.log 2) :
    ∀ t ∈ Icc (0:ℝ) 1, ℓ 0 / 2 ≤ ℓ t := by
  have hp := d.pos 0 (left_mem_Icc.mpr zero_le_one)
  let S := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ ℓ t ≤ ℓ 0 / 2}
  have compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le d.cont continuousOn_const)
      (fun _ ht => ht.1)
  intro t ht
  by_contra! bad
  obtain ⟨s,hs,first⟩ := compact.exists_isLeast ⟨t,ht,bad.le⟩
  have ps : 0 < s := hs.1.1.lt_of_ne fun h => by
    subst s
    exact (half_lt_self hp).not_ge hs.2
  have prev : ∀ t ∈ Ioo (0:ℝ) s, ℓ 0/2 ≤ ℓ t := by
    intro v hv
    by_contra! neg
    exact hv.2.not_ge (first (show v ∈ S from
      ⟨⟨hv.1.le,hv.2.le.trans hs.1.2⟩,neg.le⟩))
  have h := (d.bound hc hb hp hq ⟨ps,hs.1.2⟩ prev).trans_lt small
  have e := Real.log_le_log (d.pos s hs.1) hs.2
  rw [Real.log_div hp.ne' (by norm_num)] at e
  linarith [(abs_lt.mp h).1]

theorem Path.change (d : Path ℓ ℓ C b) (h : Path ℓ f C b)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (hq : b / ℓ 0 ≤ q) (small : rate C (2*q) < Real.log 2) :
    |Real.log (f 1 / f 0)| ≤ rate C (2*q) := by
  rw [Real.log_div (h.pos 1 (right_mem_Icc.mpr zero_le_one)).ne'
    (h.pos 0 (left_mem_Icc.mpr zero_le_one)).ne']
  exact h.bound hc hb (d.pos 0 (left_mem_Icc.mpr zero_le_one)) hq ⟨zero_lt_one,le_rfl⟩
    (fun t ht => d.length hc hb hq small _ (Ioo_subset_Icc_self ht))

end LogScale

end Ricci5.Kummer.MovingCap
