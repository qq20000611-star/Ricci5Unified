import Ricci5.KummerAtlasHeatHolder

/-! # Local Hölder bounds for cutoff functions, finite sums, and chart changes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

lemma near_dist (h : Near z y t) (d : t ≤ 1) : dist y z ≤ t := by
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  exact max_le (h.time.trans (sq_le h.nn d)) h.space

namespace Local

theorem neg (a : Local T α F z) : Local T α (fun y => -F y) z := by
  simpa only [zero_sub] using (const 0).sub a

theorem sum {I : Type*} {f : I → Field} (s : Finset I) (h : ∀ i ∈ s, Local T α (f i) z) :
    Local T α (fun y => ∑ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i s e u =>
    simp only [Finset.sum_insert e]
    exact (h i (by simp)).add (u (fun j a => h j (by simp [a])))

theorem total {I : Type*} [Fintype I] {f : I → Field} (h : ∀ i, Local T α (f i) z) :
    Local T α (fun y => ∑ i, f i y) z := sum _ fun i _ => h i

theorem c1 (k : Fraction α) (h : ContDiffAt ℝ 1 F z) : Local T α F z := by
  obtain ⟨C,D,a,b⟩ := h.exists_lipschitzOnWith
  let A := |F z|+1
  have p : 0 < A := by unfold A; positivity
  let S := D ∩ {y | |F y| < A}
  have r : S ∈ 𝓝 z := inter_mem a
    (h.continuousAt.abs (gt_mem_nhds (show |F z| < A by unfold A; linarith)))
  refine of_bounds (M:=A) (N:=(C:ℝ)+2*A) ?_ ?_ (mem_nhdsWithin_of_mem_nhds r)
  · exact fun _ y => le_of_lt y.2
  intro x j y l t e n
  rcases le_total t 1 with d|d
  · rw [←Real.dist_eq]
    apply (b.dist_le_mul y l.1 x j.1).trans
    exact mul_le_mul (by linarith) ((near_dist n d).trans
      ((Real.rpow_one t).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge e d k.lt.le)))
      dist_nonneg (by positivity)
  apply (abs_sub _ _).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow d k.pos.le))
  have q := show |F x| < A from j.2
  have w := show |F y| < A from l.2
  linarith [(show (0:ℝ) ≤ C by positivity)]

end Local

end Ricci5.AtlasHeat
