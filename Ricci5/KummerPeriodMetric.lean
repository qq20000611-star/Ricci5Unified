import Ricci5.KummerPeriodContraction
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Differentiating the metric pairing of two-forms in a frame
orthonormal at the observation. The derivative of the volume density
drops out because the two forms are orthogonal there. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric
open scoped Matrix.Norms.Operator
variable {t : ℝ} {g A : ℝ → Mat4} {v D B : Mat4}

def test (B : Mat4) : Mat4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => pair A B
    map_add' := by
      intro P Q
      rw [pair,pair,pair,tensor_add,add_div]
    map_smul' := by
      intro c P
      change pair (c • P) B=c*pair P B
      rw [pair,pair,as_trace,as_trace,Matrix.smul_mul,trace_smul,smul_eq_mul]
      ring
  }

theorem inverse_jet (g0 : g t=1) (dg : HasDerivAt g v t) :
    HasDerivAt (fun s => (g s)⁻¹) (-v) t := by
  have h := (hasFDerivAt_ringInverse (𝕜:=ℝ) (1 : Mat4ˣ)).comp_hasDerivAt_of_eq t dg g0.symm
  simp only [inv_one,Units.val_one,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,one_mul,mul_one] at h
  simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using! h

def raised (g A : Mat4) := g⁻¹*A*g⁻¹

theorem raised_jet (g0 : g t=1) (dg : HasDerivAt g v t) (s : vᵀ=v) (dA : HasDerivAt A D t) :
    HasDerivAt (fun r => raised (g r) (A r)) (D-action v (A t)) t := by
  have d := inverse_jet g0 dg
  apply ((d.fun_mul dA).fun_mul d).congr_deriv
  rw [g0,inv_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,action,s,
    Matrix.neg_mul,Matrix.mul_neg]
  abel

def weighted (g A B : Mat4) (ρ : ℝ) := ρ*pair (raised g A) B

theorem weighted_jet {ρ : ℝ → ℝ} {k : ℝ} (g0 : g t=1) (dg : HasDerivAt g v t)
    (s : vᵀ=v) (dA : HasDerivAt A D t) (a : (A t)ᵀ= -(A t)) (b : Bᵀ= -B)
    (orth : pair (A t) B=0) (unit : ρ t=1) (dr : HasDerivAt ρ k t) :
    HasDerivAt (fun r => weighted (g r) (A r) B (ρ r))
      (pair D B-tensorPair v (J (A t) B)) t := by
  have d := (test B).hasFDerivAt.comp_hasDerivAt t (raised_jet g0 dg s dA)
  apply (dr.fun_mul d).congr_deriv
  change k*pair (raised (g t) (A t)) B+ρ t*pair (D-action v (A t)) B=_
  rw [g0,raised,inv_one,Matrix.one_mul,Matrix.mul_one,orth,unit,mul_zero,zero_add,one_mul]
  rw [←contraction a b s,pair,tensor_sub,sub_div]
  rfl

end Ricci5.PeriodMoments.PeriodForm
