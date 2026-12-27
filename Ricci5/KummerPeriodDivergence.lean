import Ricci5.KummerPeriodParity

/-! Symmetry, trace and divergence of the period test in a parallel
orthonormal quaternion frame. The derivative of the negative two-form
is required to be negative in each direction, and its alternation zero. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

theorem orthogonal {A B : Mat4} (p : PositiveForm 1 1 A) (m : NegativeForm B) :
    tensorPair A B=0 := by
  have h := p.2 _ m.1
  rw [m.2 _ p.1,weighted,raised,inv_one,Matrix.one_mul,Matrix.mul_one,one_mul,pair] at h
  linarith

theorem trace_free {A B : Mat4} (p : PositiveForm 1 1 A) (m : NegativeForm B) :
    trace (J A B)=0 := (as_trace A B).symm.trans (orthogonal p m)

theorem symmetric (a b : Fin 3 → ℝ) :
    (J (rightQuaternion a) (quaternionMatrix b))ᵀ=J (rightQuaternion a) (quaternionMatrix b) := by
  rw [J,transpose_mul,transpose_transpose,(positive_quaternion a).1,(negative_quaternion b).1,
    Matrix.mul_neg,Matrix.mul_neg,right_commutes]

def closed (D : Fin 4 → Mat4) : Prop :=
  ∀ i j k, D i k j=D k i j+D j k i

def divTest (A : Mat4) (D : Fin 4 → Mat4) (k : Fin 4) := ∑ i, J A (D i) i k

theorem div_identity {A : Mat4} (a : Aᵀ= -A) {D : Fin 4 → Mat4} (d : closed D) (k) :
    2*divTest A D k=tensorPair A (D k) := by
  let u := ∑ i, ∑ j, A i j*D i k j
  have s : (∑ i, ∑ j, A i j*D j k i)= -u := by
    rw [Finset.sum_comm]
    unfold u
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [skew_entry a j i,neg_mul]
  have t : u=tensorPair A (D k)+(∑ i, ∑ j, A i j*D j k i) := by
    unfold u tensorPair
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [d i j k,mul_add]
  have e : divTest A D k=u := by
    simp only [divTest,J,Matrix.mul_apply,transpose_apply,u]
  linarith

theorem divergence_free {A : Mat4} {D : Fin 4 → Mat4} (p : PositiveForm 1 1 A)
    (m : ∀ i, NegativeForm (D i)) (d : closed D) : divTest A D=0 := by
  funext k
  change divTest A D k=0
  linarith [div_identity p.1 d k,orthogonal p (m k)]

theorem TT (a b : Fin 3 → ℝ) {D : Fin 4 → Mat4}
    (m : ∀ i, NegativeForm (D i)) (d : closed D) :
    let Z := J (rightQuaternion a) (quaternionMatrix b)
    Zᵀ=Z ∧ trace Z=0 ∧ divTest (rightQuaternion a) D=0 :=
  ⟨symmetric a b,trace_free (positive_quaternion a) (negative_quaternion b),
    divergence_free (positive_quaternion a) m d⟩

end Ricci5.PeriodMoments.PeriodForm
