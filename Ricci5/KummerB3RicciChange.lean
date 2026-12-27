import Ricci5.KummerB3Field

/-!
# Ricci–DeTurck by difference of connections

All tensors and all derivatives are evaluated before taking the trace.
This keeps the second derivatives in their original order, including in
the linear transverse Ricci variation. In particular the expansion uses
no estimate for the background curvature in an axial difference quotient.
-/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {ι : Type*} [Fintype ι]
abbrev Array₂ (ι : Type*) := Matrix ι ι ℝ
abbrev First (ι : Type*) := ι → Array₂ ι
abbrev Second (ι : Type*) := ι → First ι

def koszul (A : First ι) (i j l : ι) := A i j l + A j i l - A l i j

/-- Difference of the two Levi-Civita connections. -/
def gamma (d : Array₂ ι) (A : First ι) : Conn ι :=
  fun i j k => (∑ l, d k l * koszul A i j l)/2

/-- Difference-of-connections vector with index lowered using the new metric. -/
def deturck (d : Array₂ ι) (A : First ι) (j : ι) :=
  (∑ k, ∑ l, d k l * koszul A k l j)/2

def inverseD (d : Array₂ ι) (A : First ι) (i : ι) := -(d*A i*d)

/-- Check that the covector used below is exactly dual to the conventional
DeTurck vector. -/
theorem deturck_dual [DecidableEq ι] {g d : Array₂ ι} (h : g*d = 1)
    (A : First ι) (j : ι) :
    ∑ i, g j i * (∑ k, ∑ l, d k l * gamma d A k l i) = deturck d A j := by
  have eq (k l : ι) : ∑ i, g j i * gamma d A k l i = koszul A k l j / 2 := by
    unfold gamma
    simp_rw [← mul_div_assoc,Finset.mul_sum,← mul_assoc,← Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,← Matrix.mul_apply,h,Matrix.one_apply]
    simp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold deturck
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [mul_left_comm (g j _) (d k l),← Finset.mul_sum,eq,mul_div_assoc]

/-- Twice the linearization of Ricci in the covariant Hessian B. -/
def twiceLinear (b : Array₂ ι) (B : Second ι) (i j : ι) :=
  2 * ∑ k, (gamma b (B k) i j k - gamma b (B j) i k k)

/-- The full principal term, before separating the fibre and axial indices. -/
def principal (b : Array₂ ι) (B : Second ι) (i j : ι) :=
  twiceLinear b B i j - (deturck b (B i) j + deturck b (B j) i)

def changeD (d : Array₂ ι) (A : First ι) (B : Second ι) (a : ι) : Conn ι :=
  fun i j k => gamma (inverseD d A a) A i j k + gamma d (B a) i j k

def deturckD (d : Array₂ ι) (A : First ι) (B : Second ι) (i j : ι) :=
  deturck (inverseD d A i) A j + deturck d (B i) j

/-- ∇ᴳᵢVⱼ + ∇ᴳⱼVᵢ, using the symmetric connection difference. -/
def lieDeturck (d : Array₂ ι) (A : First ι) (B : Second ι) (i j : ι) :=
  deturckD d A B i j + deturckD d A B j i -
    2 * ∑ k, gamma d A i j k * deturck d A k

def modified (d : Array₂ ι) (A : First ι) (B : Second ι) (i j : ι) :=
  2*ricciChange (gamma d A) (changeD d A B) i j - lieDeturck d A B i j

theorem gamma_sub (b d : Array₂ ι) (A : First ι) (i j k) :
    gamma (d-b) A i j k = gamma d A i j k - gamma b A i j k := by
  simp only [gamma,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_div]

theorem gamma_add (b : Array₂ ι) (A C : First ι) (i j k) :
    gamma b (fun a => A a+C a) i j k = gamma b A i j k + gamma b C i j k := by
  have e (l) : koszul (fun a => A a+C a) i j l = koszul A i j l + koszul C i j l := by
    simp only [koszul,Matrix.add_apply]; ring
  simp only [gamma,e,mul_add,Finset.sum_add_distrib,add_div]

theorem deturck_sub (b d : Array₂ ι) (A : First ι) (i) :
    deturck (d-b) A i = deturck d A i - deturck b A i := by
  simp only [deturck,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_div]

theorem deturck_add (b : Array₂ ι) (A C : First ι) (i) :
    deturck b (fun a => A a+C a) i = deturck b A i + deturck b C i := by
  have e (k l) : koszul (fun a => A a+C a) k l i = koszul A k l i + koszul C k l i := by
    simp only [koszul,Matrix.add_apply]; ring
  simp only [deturck,e,mul_add,Finset.sum_add_distrib,add_div]

def quadraticRicci (d : Array₂ ι) (A : First ι) (i j : ι) :=
  2*(∑ k, ((gamma (inverseD d A k) A i j k - gamma (inverseD d A j) A i k k) +
    ∑ l, (gamma d A k l k*gamma d A i j l - gamma d A j l k*gamma d A i k l))) -
  (deturck (inverseD d A i) A j + deturck (inverseD d A j) A i) +
    2*∑ k, gamma d A i j k * deturck d A k

/-- The residual difference is an exact sum of four pieces. -/
theorem decomposition (d b : Array₂ ι) (A : First ι) (U E : Second ι) (i j : ι) :
    modified d A (fun a k => U a k + E a k) i j =
      principal b U i j + (quadraticRicci d A i j +
        principal (d-b) U i j + principal d E i j) := by
  simp only [modified,lieDeturck,deturckD,ricciChange,changeD,principal,twiceLinear,
    quadraticRicci,gamma_add,deturck_add,gamma_sub,deturck_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end Ricci5.Kummer.Projection.Tensor
