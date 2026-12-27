import Ricci5.EguchiHansonKahlerRates
import Ricci5.MetricScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Convert the Kähler identity to two directional Christoffel terms of
the first kind. All directions are constant in the affine coordinates. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

def evalG (a : ℝ) (u v x : R) := u ⬝ᵥ (gram a x *ᵥ v)

theorem evalG_sum (a : ℝ) (u v x : R) :
    evalG a u v x=∑ i, ∑ j, u i*v j*gram a x i j := by
  simp only [evalG,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem evalG_diff (ha : 0<a) (u v : R) : Differentiable ℝ (evalG a u v) := by
  simp only [funext (evalG_sum a u v)]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    ((gram_smooth ha i j).differentiable (by norm_num)).const_mul _

theorem evalG_rate (ha : 0<a) (p w : C2) (u v : R) :
    fderiv ℝ (fun y => realPair (frame a y) (coord.symm u) (coord.symm v)) p w =
      fderiv ℝ (evalG a u v) (coord p) (coord w) := by
  have e : (fun y => realPair (frame a y) (coord.symm u) (coord.symm v)) =
      evalG a u v ∘ coord := by
    funext y
    simp [evalG,gram_value]
  rw [e,((evalG_diff ha u v _).hasFDerivAt.comp p coord.hasFDerivAt).fderiv]
  rfl

theorem evalG_partial (ha : 0<a) (x u v : R) (l : Fin 4) :
    D (evalG a u v) l x =
      ∑ i, ∑ j, u i*v j * D (fun y => gram a y i j) l x := by
  let f (i j : Fin 4) (y : R) := u i * v j * gram a y i j
  have h (i j) : DifferentiableAt ℝ (f i j) x :=
    ((gram_smooth ha i j).differentiable (by norm_num) _).const_mul _
  rw [funext (evalG_sum a u v),partial_sum_at (f:=fun i y => ∑ j, f i j y)
    (fun i => DifferentiableAt.fun_sum fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ =>
    (partial_sum_at (f:=f i) (h i) l).trans (Finset.sum_congr rfl fun j _ =>
      partial_scale _ _ _ _)

theorem rate_expand (f : R → ℝ) (x u : R) :
    fderiv ℝ f x u=∑ i, u i*D f i x := by
  conv_lhs => arg 2; rw [← decomp u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (fderiv ℝ f x) _ _

theorem evalG_repeat (ha : 0<a) (x u : R) (l : Fin 4) :
    fderiv ℝ (evalG a u (ax l)) x u =
      ∑ i, ∑ j, u i*u j * D (fun y => gram a y j l) i x := by
  rw [rate_expand]
  simp [evalG_partial ha,ax,Pi.single_apply,Finset.mul_sum,mul_assoc]

def quad (v : R) (f : Fin 4 → Fin 4 → ℝ) := ∑ i, ∑ j, v i*v j*f i j

theorem first_diag (ha : 0<a) (x u : R) (l : Fin 4) :
    quad u (firstKind (gram a) x l) =
      fderiv ℝ (evalG a u (ax l)) x u - D (evalG a u u) l x/2 := by
  rw [evalG_repeat ha,evalG_partial ha]
  have e : (∑ i, ∑ j, u i*u j * D (fun y => gram a y i l) j x) =
      ∑ i, ∑ j, u i*u j * D (fun y => gram a y j l) i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (u _)]
  have c (i j : Fin 4) : u i*u j*firstKind (gram a) x l i j =
      (u i*u j*D (fun y => gram a y j l) i x + u i*u j*D (fun y => gram a y i l) j x -
        u i*u j*D (fun y => gram a y i j) l x)/2 := by unfold firstKind; ring
  simp only [quad,c,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [e]
  ring

theorem evalG_turn (a : ℝ) (u : C2) :
    evalG a (coord (Complex.I • u)) (coord (Complex.I • u))=evalG a (coord u) (coord u) := by
  funext x
  simp only [evalG,gram_value,ContinuousLinearEquiv.symm_apply_apply,realPair,turn,
    HermitianCoframe.smul_right,neg_mul,mul_neg,← mul_assoc,Complex.I_mul_I,neg_neg,one_mul]

theorem first_pair (ha : 0<a) (p u : C2) (l : Fin 4) :
    quad (coord u) (firstKind (gram a) (coord p) l) +
      quad (coord (Complex.I • u)) (firstKind (gram a) (coord p) l)=0 := by
  rw [first_diag ha,first_diag ha,evalG_turn]
  have s := pair_closed ha p u (coord.symm (ax l))
  have r := evalG_rate ha p u (coord u) (ax l)
  have t := evalG_rate ha p (Complex.I • u) (coord (Complex.I • u)) (ax l)
  have c := evalG_rate ha p (coord.symm (ax l)) (coord u) (coord u)
  simp only [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply] at r t c
  rw [r,t,c] at s
  change _ = D (evalG a (coord u) (coord u)) l (coord p) at s
  linarith only [s]

end Ricci5.Kummer.EHMaximum.RealChart
