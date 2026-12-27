import Ricci5.KummerParametrixTerm

/-! # Finite rows of transported operators and the contraction estimate -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

variable {J : Type*} [Fintype J] {a : I → J → Term I T α}

def run (a : I → J → Term I T α) (U : I → Tower) (i : I) (z : Y) :=
  ∑ j, (a i j).apply U z

def localize (T : ℝ) (f : I → Field) (i : I) := extend T (f i)

def matrix (a : I → J → Term I T α) (U : I → Tower) := localize T (run a U)

theorem matrix_sub (a : I → J → Term I T α) (U V : I → Tower) :
    matrix a U - matrix a V = matrix a (U-V) := by
  funext i z
  by_cases k : z ∈ slab T
  · simp only [Pi.sub_apply,matrix,localize,ext_eq _ k,run,Term.sub,Finset.sum_sub_distrib]
  simp only [Pi.sub_apply,matrix,localize,ext_out _ k,sub_zero]

theorem matrix_estimate (h : Window T α δ)
    (l : ∀ i, ∑ j, (a i j).price δ ≤ C) (k : 0 ≤ C)
    (p : Control T α M P₁) : Source T α (C*M) (matrix a P₁) := by
  have q := p.nn
  refine ⟨mul_nonneg k q,fun i => extend_rough h.frac (mul_nonneg k q) ?_ ?_⟩
  · intro z e
    rw [run]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (fun j _ => ((a i j).estimate h p).1 _ e)).trans
      (by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (l i) q)
  intro z x y v r d u
  rw [run,run,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun j _ => ((a i j).estimate h p).2 x v d u)).trans
    (by rw [←Finset.sum_mul,←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (l i) q) (by positivity))

theorem matrix_small (h : Window T α δ)
    (l : ∀ i, ∑ j, (a i j).price δ ≤ C) (k : 0 ≤ C) (M : ℝ) :
    Small T α M C (matrix a) := by
  refine ⟨?_,k,fun U V _ _ _ p => ?_⟩
  · apply Source.eq_zero (T:=T) (α:=α)
    simpa only [mul_zero] using matrix_estimate h l k (Control.zero T α)
  rw [matrix_sub]
  exact matrix_estimate h l k p

theorem finite_system (h : Window T α δ)
    (l : ∀ i, ∑ j, (a i j).price δ ≤ C) (k : 0 ≤ C)
    (e : C*cost₂ α ≤ 1/2) (b : Source T α M f) :
    ∃ U, Control T α (budget α M) U ∧
      ∀ i, ∀ z ∈ slab T, P (U i) z = f i z + ∑ j, (a i j).apply U z := by
  obtain ⟨U,q⟩ := (matrix_small h l k _).exists_solution h b e
  refine ⟨U,q.control,fun i z x => ?_⟩
  rw [q.equation i x,Pi.add_apply,Pi.add_apply,matrix,localize,ext_eq _ x]
  rfl

end Ricci5.Parametrix
