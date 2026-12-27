import Ricci5.KummerA2Leibniz

/-! # Product estimates for the cutoff and the local heat jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

@[simp] theorem degree_reverse (w : Word) : degree w.reverse = degree w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih,add_comm]

variable {U V : Tower} {z : Y} {b C M p : ℝ}

theorem distribute_bound (d : 0 < b)
    (h : ∀ w, degree w ≤ 5 → |U w z| ≤ C * b^(-(degree w:ℝ)))
    (j : ∀ w, degree w ≤ 5 → |V w z| ≤ M * b^(p-degree w))
    (w s t : Word) (l : degree w + degree s + degree t ≤ 5) :
    |distribute U V w s t z| ≤ 2^w.length * (C*M) *
      b^(p-degree w-degree s-degree t) := by
  induction w generalizing s t with
  | nil =>
    simp only [distribute,Pi.mul_apply,degree_nil,List.length_nil,pow_zero,one_mul,
      Nat.cast_zero,sub_zero,abs_mul]
    have u := h s (by omega)
    apply (mul_le_mul u (j t (by omega)) (abs_nonneg _) ((abs_nonneg _).trans u)).trans_eq
    rw [mul_mul_mul_comm,←Real.rpow_add d]
    ring_nf
  | cons i w ih =>
    rw [degree_cons] at l
    rw [distribute,Pi.add_apply]
    apply (abs_add_le _ _).trans
    apply (add_le_add (ih (i::s) t (by rw [degree_cons]; omega))
      (ih s (i::t) (by rw [degree_cons]; omega))).trans_eq
    simp only [List.length_cons,degree_cons,Nat.cast_add,pow_succ]
    ring_nf

theorem product_rate {u v : Family} {w : Word} (d : 0 < b) (c : 0 ≤ C) (m : 0 ≤ M)
    (h : ∀ w, degree w ≤ 5 → |u b w z| ≤ C * b^(-(degree w:ℝ)))
    (j : ∀ w, degree w ≤ 5 → |v b w z| ≤ M * b^(p-degree w))
    (l : degree w ≤ 5) :
    |product u v b w z| ≤ 32 * (C*M) * b^(p-degree w) := by
  have e := distribute_bound d h j w.reverse [] [] (by simpa using l)
  simp only [degree_reverse,List.length_reverse,degree_nil,Nat.cast_zero,sub_zero] at e
  apply e.trans
  have a : (2:ℝ)^w.length ≤ 32 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((length_degree w).trans l)).trans
      (by norm_num)
  gcongr

end Ricci5.Kummer.AxisHeat
