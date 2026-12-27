import Ricci5.KummerB2Pull
import Ricci5.MetricScaling

/-! # Prescribing the first two jets of a coordinate change -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

abbrev Coef₂ := IX → IX → IX → ℝ

def polynomial (q : X) (A : Mx) (B : Coef₂) (x : X) : X :=
  fun i => q i + (∑ j, A i j*x j) + (1/2) * ∑ j, ∑ k, B i j k*x j*x k

variable (q : X) (A : Mx) (B : Coef₂)

theorem polynomial_smooth : ContDiff ℝ ∞ (polynomial q A B) := by
  unfold polynomial
  fun_prop

theorem polynomial_zero : polynomial q A B 0 = q := by
  funext i
  simp [polynomial]

theorem proj_d (i j : IX) (x : X) :
    D (fun y : X => y i) j x = if i = j then 1 else 0 := by
  rw [partialDeriv,(hasFDerivAt_apply (𝕜:=ℝ) i x).fderiv]
  simp [Pi.single_apply]

theorem linear_d (v : X) (x : X) (k) :
    D (fun y : X => ∑ j, v j*y j) k x = v k := by
  have e (j : IX) := differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=x)) j
  rw [partial_sum (F:=fun j y => v j*y j) (fun j => (e j).const_mul _)]
  have y j : D (fun x : X => v j*x j) k x = v j * (if j=k then 1 else 0) :=
    (LocalMetric.partial_scale _ _ _ _).trans (by rw [proj_d])
  simp [y]

theorem quadratic_d (b : IX → IX → ℝ) (s : ∀ i j, b i j = b j i) (x : X) (l) :
    D (fun y : X => (1/2)* ∑ j, ∑ k, b j k*y j*y k) l x =
      ∑ k, b l k*x k := by
  have e (j : IX) : DifferentiableAt ℝ (fun y : X => y j) x :=
    differentiableAt_pi.mp differentiableAt_id j
  let f := fun (j k : IX) (y : X) => b j k*y j*y k
  have a j k : DifferentiableAt ℝ (f j k) x := ((e j).const_mul _).mul (e k)
  have c j : DifferentiableAt ℝ (fun y => ∑ k, f j k y) x :=
    DifferentiableAt.fun_sum fun k _ => a j k
  have d j k : D (f j k) l x =
      (if j=l then b j k*x k else 0) + (if k=l then b j k*x j else 0) := by
    unfold f
    rw [partial_mul_at ((e j).const_mul _) (e k),LocalMetric.partial_scale,proj_d,proj_d]
    split_ifs <;> simp
  rw [LocalMetric.partial_scale,partial_sum (F:=fun j y => ∑ k, f j k y) c]
  simp_rw [partial_sum (fun k => a _ k),d,Finset.sum_add_distrib]
  simp [s _ l]
  ring

theorem jac_polynomial (s : ∀ i j k, B i j k = B i k j) (x : X) (i l) :
    jac (polynomial q A B) x i l = A i l + ∑ k, B i l k*x k := by
  unfold jac polynomial
  have a : DifferentiableAt ℝ (fun y : X => ∑ j, A i j*y j) x := by fun_prop
  have b : DifferentiableAt ℝ (fun y : X => (1/2)* ∑ j, ∑ k, B i j k*y j*y k) x := by
    fun_prop
  rw [partial_add (a.const_add _) b,partial_add (differentiableAt_const _) a,
    quadratic_d _ (s i),linear_d]
  simp

theorem jac_zero (s : ∀ i j k, B i j k = B i k j) : jac (polynomial q A B) 0 = A := by
  ext i j
  simp [jac_polynomial q A B s]

theorem jac_second (s : ∀ i j k, B i j k = B i k j) (x : X) (i j l) :
    matD (jac (polynomial q A B)) l x i j = B i j l := by
  simp only [matD,jac_polynomial q A B s]
  have a : DifferentiableAt ℝ (fun y : X => ∑ k, B i j k*y k) x := by fun_prop
  rw [partial_add (differentiableAt_const _) a,linear_d]
  simp

end Local
end Ricci5.Kummer.AxialGauge
