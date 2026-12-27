import Ricci5.KummerA6Touch

/-! # Moving tests obtained from all frozen tests without differentiating the test -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

variable [NormedSpace ℝ E] {R : ℝ → ℝ → E}

omit [NormedSpace ℝ E] in
theorem Sub.int (k : Sub a b x y) {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le k.order]
  exact hf.mono (Icc_subset_Icc k.left k.right)

theorem Control.frozen [CompleteSpace E] (h : Control A a b C q)
    (k : Sub a b x y) (c : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ Icc a b))
    (e : ∀ ⦃s t⦄, Sub a b s t → A s t = ∫ u in s..t, R s u) :
    value A x y = ∫ u in x..y, R u u := by
  have j : ContinuousOn (fun u => R u u) (Icc a b) :=
    c.comp (continuous_id.prodMk continuous_id).continuousOn fun _ f => ⟨f,f⟩
  let d := fun t => ∫ u in a..t, R u u
  have q' {s t} (i : Sub a b s t) : d t - d s = ∫ u in s..t, R u u := by
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (Sub.int ⟨le_rfl,i.left,i.first.2⟩ j) (i.int j)).symm
  rw [←q' k]
  apply h.touched k
  intro ε hε
  obtain ⟨δ,p,g⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous c) ε hε
  refine ⟨δ,p,?_⟩
  intro s t i m
  have l : ContinuousOn (R s) (Icc a b) :=
    c.comp (continuous_const.prodMk continuous_id).continuousOn fun _ f => ⟨i.first,f⟩
  rw [q' i,e i,dist_eq_norm,←intervalIntegral.integral_sub (i.int l) (i.int j)]
  have z := sub_nonneg.mpr i.order
  nth_rw 1 [←abs_of_nonneg z]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [uIoc_of_le i.order] at hu
  have v : u ∈ Icc a b := ⟨i.left.trans hu.1.le,hu.2.trans i.right⟩
  have w : dist (s,u) (u,u) < δ := by
    simp only [Prod.dist_eq,dist_self,max_lt_iff]
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
    exact ⟨lt_of_le_of_lt (sub_le_sub_right hu.2 _) m,p⟩
  rw [←dist_eq_norm]
  exact (g (s,u) ⟨i.first,v⟩ (u,u) ⟨v,v⟩ w).le

end Sewing

end Ricci5.A6
