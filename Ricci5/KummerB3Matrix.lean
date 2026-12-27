import Ricci5.KummerB3Orders
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Componentwise inverse estimates and a quantitative perturbation threshold -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection
variable {Ω : Type*}
open Matrix
namespace Entries
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {a b c : ℝ}

def Size {ι κ : Type*} (M : Matrix ι κ ℝ) (C : ℝ) := ∀ i j, |M i j| ≤ C

omit [Fintype I] [Fintype K] in
theorem Size.mul {A : Matrix I J ℝ} {B : Matrix J K ℝ}
    (h : Size A a) (k : Size B b) (ha : 0 ≤ a) :
    Size (A*B) (Fintype.card J * (a*b)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _l : J, a*b := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul]
      exact mul_le_mul (h i l) (k l j) (abs_nonneg _) ha
    _ = _ := by simp

theorem exists_size [Nonempty I] [Nonempty J] (A : Matrix I J ℝ) :
    ∃ i j, Size A |A i j| := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (fun x : I × J => |A x.1 x.2|)
    Finset.univ_nonempty
  exact ⟨p.1,p.2,fun i j => hp (i,j) (Finset.mem_univ _)⟩

variable [DecidableEq I] {A B C D : Matrix I I ℝ}

theorem difference (ha : A*B = 1) (hc : D*C = 1) :
    A-D = A*(C-B)*D := by
  have hcd : C*D = 1 := mul_eq_one_comm.mp hc
  rw [Matrix.mul_sub,Matrix.sub_mul,ha,Matrix.one_mul,Matrix.mul_assoc,hcd,Matrix.mul_one]

def threshold (I : Type*) [Fintype I] (K : ℝ) :=
  1 / (2 * (Fintype.card I : ℝ)^2 * K)

omit [DecidableEq I] in
theorem threshold_pos [Nonempty I] (ha : 0 < a) : 0 < threshold I a := by
  unfold threshold; positivity

/-- The inverse of B is A, that of C is D. The size of D need not be assumed. -/
theorem inverse_le [Nonempty I] (ha : 0 < a)
    (hab : A*B = 1) (hdc : D*C = 1) (h : Size A a)
    (k : Size (C-B) (threshold I a)) : Size D (2*a) := by
  obtain ⟨i,j,r⟩ := exists_size D
  have he := ((h.mul k ha.le).mul r (by have := threshold_pos (I := I) ha; positivity)) i j
  rw [← difference hab hdc, Matrix.sub_apply] at he
  have eq : (Fintype.card I:ℝ) * ((Fintype.card I:ℝ) * (a*threshold I a) * |D i j|) =
      |D i j|/2 := by
    have hn : (0:ℝ) < Fintype.card I := by positivity
    unfold threshold
    field_simp
  rw [eq] at he
  have hl : |D i j| ≤ 2*a := by
    have hz := abs_sub_abs_le_abs_sub (D i j) (A i j)
    rw [abs_sub_comm] at hz
    linarith [h i j]
  exact fun m n => (r _ _).trans hl

end Entries

def MatBig {I J : Type*} (z : Zone Ω) (w : Ω → ℝ) (f : Ω → Matrix I J ℝ) :=
  ∀ i j, Big z w (fun x => f x i j)

namespace MatBig
open Entries
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {z : Zone Ω} {w v : Ω → ℝ} {A B : Ω → Matrix I J ℝ} {C : Ω → Matrix J K ℝ}

theorem uniform (h : MatBig z w A) :
    ∃ L ≥ 1, ∀ i j, Bounds z w (fun x => A x i j) L := by
  obtain ⟨L,hl,r⟩ := Big.uniform (F := fun p : I × J => fun x => A x p.1 p.2)
    (fun p => h p.1 p.2)
  exact ⟨L,hl,fun i j => r (i,j)⟩

omit [Fintype I] [Fintype J] in
theorem sub (h : MatBig z w A) (k : MatBig z w B) :
    MatBig z w (fun x => A x-B x) := fun i j => (h i j).sub (k i j)
omit [Fintype I] [Fintype J] in
theorem add (h : MatBig z w A) (k : MatBig z w B) :
    MatBig z w (fun x => A x+B x) := fun i j => (h i j).add (k i j)

omit [Fintype I] [Fintype J] in
theorem transpose (h : MatBig z w A) : MatBig z w (fun x => (A x)ᵀ) :=
  fun i j => h j i

omit [Fintype I] [Fintype K] in
theorem mul (h : MatBig z w A) (k : MatBig z v C) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    MatBig z (fun x => w x*v x) (fun x => A x*C x) := by
  intro i j
  simp only [mul_apply]
  apply Big.sum (fun x => mul_nonneg (hw x) (hv x))
  exact fun l => (h i l).mul (k l j)

variable [DecidableEq I] {g b : Ω → Matrix I I ℝ} {L : ℝ}

theorem inverse (h : MatBig z 1 g) (e : ∀ x, b x * g x = 1)
    (hl : 0 ≤ L) (k : ∀ x, Size (b x) L) : MatBig z 1 b := by
  obtain ⟨D,hd,a⟩ := h.uniform
  let n := (Fintype.card I:ℝ)
  let Q := max 1 (max L (n^2*L^2*D))
  have q : L ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have q' : n^2*L^2*D ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  intro i j
  refine ⟨Q,le_max_left _ _,?_,?_,?_⟩
  · intro x; simpa using (k x i j).trans q
  · intro _ y _; simpa using (k y i j).trans q
  intro x y p
  have d := z.nn _ _ p
  have diff : Size (g y-g x) (D*z.d x y) := by
    intro r s
    rw [Matrix.sub_apply,abs_sub_comm]
    simpa using (a r s).osc x y p
  have hp := zero_le_one.trans hd
  have h₁ := ((k x).mul diff hl).mul (k y) (by positivity)
  rw [← difference (e x) (e y)] at h₁
  rw [Pi.one_apply,mul_one]
  exact (h₁ i j).trans ((le_of_eq (by unfold n; ring)).trans
    (mul_le_mul_of_nonneg_right q' d))

end MatBig
end Ricci5.Kummer.Projection
