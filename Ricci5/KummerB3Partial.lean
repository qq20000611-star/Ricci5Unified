import Ricci5.KummerB3Twist

/-! # Differentiation of the two contractions before changing connection -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

variable {A : Space5 → First D}

def diff₁ (A : Space5 → First D) (x : Space5) (a : D) : First D :=
  fun i => .of fun j l => ∂ₓ (fun y => A y i j l) a x

theorem diff_koszul (h : ∀ i j k, DifferentiableAt ℝ (fun y => A y i j k) x)
    (i j l : D) : DifferentiableAt ℝ (fun y => koszul (A y) i j l) x :=
  ((h i j l).fun_add (h j i l)).sub (h l i j)

theorem koszul_rate (h : ∀ i j k, DifferentiableAt ℝ (fun y => A y i j k) x)
    (i j l a : D) :
    ∂ₓ (fun y => koszul (A y) i j l) a x = koszul (diff₁ A x a) i j l := by
  simp only [partialDeriv,diff₁,koszul,of_apply,
    fderiv_fun_sub ((h i j l).fun_add (h j i l)) (h l i j),
    fderiv_fun_add (h i j l) (h j i l),
    _root_.add_apply,_root_.sub_apply]

theorem partial_half {v : Space5 → ℝ} (h : DifferentiableAt ℝ v x) (a : D) :
    ∂ₓ (fun y => v y/2) a x = ∂ₓ v a x /2 := by
  simp only [div_eq_mul_inv,partial_mul_at h (differentiableAt_const _),
    partialDeriv_const,mul_zero,add_zero]

theorem rate_gamma (hf : EntryDiff f x)
    (h : ∀ i j k, DifferentiableAt ℝ (fun y => A y i j k) x) (a i j k : D) :
    ∂ₓ (fun y => gamma (f y) (A y) i j k) a x =
      gamma (matD f a x) (A x) i j k + gamma (f x) (diff₁ A x a) i j k := by
  have r (l) := (hf k l).fun_mul (diff_koszul h i j l)
  unfold gamma
  rw [partial_half (DifferentiableAt.fun_sum (u := Finset.univ) fun l _ => r l),
    partial_sum_at (f := fun l y => f y k l * koszul (A y) i j l) r]
  simp_rw [partial_mul_at (hf _ _) (diff_koszul h _ _ _),koszul_rate h]
  rw [Finset.sum_add_distrib,add_div]; rfl

theorem rate_deturck (hf : EntryDiff f x)
    (h : ∀ i j k, DifferentiableAt ℝ (fun y => A y i j k) x) (a k : D) :
    ∂ₓ (fun y => deturck (f y) (A y) k) a x =
      deturck (matD f a x) (A x) k + deturck (f x) (diff₁ A x a) k := by
  have r (i j) := (hf i j).fun_mul (diff_koszul h i j k)
  have s (i) := DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => r i j
  unfold deturck
  rw [partial_half (DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => s i),
    partial_sum_at (f := fun i y => ∑ j, f y i j * koszul (A y) i j k) s]
  have e (i) := partial_sum_at (f := fun j y => f y i j * koszul (A y) i j k) (r i) a
  simp_rw [e]
  simp_rw [partial_mul_at (hf _ _) (diff_koszul h _ _ _),koszul_rate h]
  simp only [Finset.sum_add_distrib,add_div,matD]

end Ricci5.Kummer.Projection.Tensor.Coordinate
