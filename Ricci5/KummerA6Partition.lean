import Ricci5.KummerA6Additivity

/-! # A mesh error for all ordered partitions with arbitrary refinement patterns -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

open Finset
variable {n : ℕ} {p : ℕ → ℝ} {δ : ℝ}

structure Partition (x y : ℝ) (p : ℕ → ℝ) (n : ℕ) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  start : p 0 = x
  finish : p n = y
  mono : Monotone p
  mesh : ∀ i < n, p (i+1) - p i ≤ δ

theorem Partition.lower (r : Partition x y p n δ) (j : ℕ) : x ≤ p j :=
  r.start.symm.trans_le (r.mono (Nat.zero_le _))

theorem Partition.cell (r : Partition x y p n δ) (k : Sub a b x y) {i : ℕ} (h : i < n) :
    Sub a b (p i) (p (i+1)) :=
  ⟨k.left.trans (r.lower _),r.mono (Nat.le_succ _),((r.mono h).trans_eq r.finish).trans k.right⟩

theorem mesh_power (h : 1 < q) (p : 0 ≤ x) (e : x ≤ δ) :
    x^q ≤ δ^(q-1)*x := by
  have k := sub_pos.mpr h
  calc
    _ = x^(q-1)*x := by
      rw [←Real.rpow_add_one' p (by linarith : q-1+1 ≠ 0),sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow p e k.le) p

variable [CompleteSpace E]
theorem Control.telescope (h : Control A a b C q)
    (c : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc a b))
    (k : Sub a b x y) (r : Partition x y p n δ) :
    along (value A) p n = value A x y := by
  have l (i) (e : i ∈ range n) :
      value A (p i) (p (i+1)) = value A x (p (i+1))-value A x (p i) := by
    have j := r.cell k (mem_range.mp e)
    exact eq_sub_of_add_eq' (h.add c ⟨k.left,r.lower _,j.right⟩ ⟨r.lower _,j.order⟩).symm
  rw [along,sum_congr rfl l,sum_range_sub (fun j => value A x (p j)),r.finish,r.start,
    h.diagonal k.first,sub_zero]

theorem Control.mesh_error (h : Control A a b C q)
    (c : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc a b))
    (k : Sub a b x y) (r : Partition x y p n δ) :
    dist (along A p n) (value A x y) ≤ C/(1-ratio q)*δ^(q-1)*(y-x) := by
  rw [←h.telescope c k r]
  unfold along
  refine (dist_sum_sum_le _ _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range n, C/(1-ratio q)*δ^(q-1)*(p (i+1)-p i) := by
      apply sum_le_sum
      intro i l
      have j := r.cell k (mem_range.mp l)
      apply (h.first j).trans
      rw [mul_div_right_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mesh_power h.pos (sub_nonneg.mpr j.order) (r.mesh _ (mem_range.mp l)))
        (div_nonneg h.nn (sub_pos.mpr (ratio_lt h.pos)).le)
    _ = _ := by rw [←mul_sum,sum_range_sub,r.finish,r.start]

theorem Control.arbitrary {ι : Type*} {L : Filter ι} (h : Control A a b C q)
    (c : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc a b)) (k : Sub a b x y)
    {f : ι → ℕ → ℝ} {m : ι → ℕ} {d : ι → ℝ}
    (r : ∀ᶠ i in L, Partition x y (f i) (m i) (d i)) (z : Tendsto d L (𝓝 0)) :
    Tendsto (fun i => along A (f i) (m i)) L (𝓝 (value A x y)) := by
  have p := sub_pos.mpr h.pos
  have d := ((z.rpow_const (Or.inr p.le)).const_mul (C/(1-ratio q))).mul_const (y-x)
  rw [Real.zero_rpow p.ne',mul_zero,zero_mul] at d
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (r.mono fun _ i => h.mesh_error c k i) d

end Sewing

end Ricci5.A6
