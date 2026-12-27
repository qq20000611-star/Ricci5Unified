import Ricci5.EguchiHansonMaximum
import Mathlib.Analysis.Calculus.Deriv.Add

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Along a real line in either affine chart the covariant derivative
in an orthonormal frame is ordinary differentiation plus a skew matrix.
The second derivative below differentiates the matrix as well. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum.Rough
open CanonicalForm CapMetric

abbrev Curve := Fin 4 → ℝ → ℝ
abbrev Coeff := Fin 4 → Fin 4 → ℝ → ℝ

def along (A : Coeff) (u : Curve) : Curve :=
  fun i t => deriv (u i) t + ∑ j, A i j t * u j t

def pair (u v : Curve) (t : ℝ) := ∑ i, u i t * v i t

def Skew (A : Coeff) : Prop := ∀ i j t, A i j t= -A j i t

variable {u v : Curve} {A : Coeff}

theorem skew_pair (s : Skew A) (u v : Curve) (t : ℝ) :
    (∑ i, ∑ j, A i j t * u j t * v i t) +
    (∑ i, ∑ j, u i t * (A i j t * v j t)) = 0 := by
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [s j i t]
  ring

theorem pair_rate (s : Skew A) (hu : ∀ i, Differentiable ℝ (u i))
    (hv : ∀ i, Differentiable ℝ (v i)) (t : ℝ) :
    HasDerivAt (pair u v) (pair (along A u) v t + pair u (along A v) t) t := by
  have a := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (hu i t).hasDerivAt.fun_mul (hv i t).hasDerivAt)
  have e : pair (along A u) v t + pair u (along A v) t =
      ∑ i, (deriv (u i) t * v i t + u i t * deriv (v i) t) := by
    simp only [pair,along,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
    linarith only [skew_pair s u v t]
  rw [e]
  exact a

theorem along_diff (ha : ∀ i j, Differentiable ℝ (A i j))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (i : Fin 4) : Differentiable ℝ (along A u i) := by
  have k : ContDiff ℝ 1 (deriv (u i)) := ContDiff.deriv' (hu i)
  exact (k.differentiable (by norm_num)).add (Differentiable.fun_sum fun j _ =>
    (ha i j).mul ((hu j).differentiable (by norm_num)))

theorem second_rate (s : Skew A) (ha : ∀ i j, Differentiable ℝ (A i j))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (t : ℝ) :
    deriv (deriv (pair u u)) t =
      2*(pair (along A (along A u)) u t + pair (along A u) (along A u) t) := by
  have h (i) := (hu i).differentiable (by norm_num)
  have e : deriv (pair u u)=fun r => 2*pair (along A u) u r := by
    funext r
    rw [(pair_rate s h h r).deriv,two_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact ((pair_rate s (along_diff ha hu) h t).const_mul 2).deriv

theorem second_lower (s : Skew A) (ha : ∀ i j, Differentiable ℝ (A i j))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) :
    2*pair (along A (along A u)) u 0 ≤ deriv (deriv (pair u u)) 0 := by
  rw [second_rate s ha hu]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (by norm_num)

end Ricci5.Kummer.EHMaximum.Rough
