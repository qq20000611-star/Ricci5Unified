import Ricci5.KummerA1Weight
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integration by parts for a weight and a locally smooth input -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ}


theorem Weight.support (k : Weight K) (F : Scalar) :
    Function.support (fun w => K w * F w) ⊆ brick := by
  intro w j
  by_contra e
  exact j (by simp [k.off _ e])

theorem Weight.mul_int (k : Weight K) (f : Smooth brick F) :
    Integrable (fun w => K w * F w) := by
  apply (integrableOn_iff_integrable_of_support_subset (k.support F)).mp
  exact ContinuousOn.integrableOn_compact brick_compact
    (k.smooth.continuous.continuousOn.mul
      (fun w p => (f w p).continuousAt.continuousWithinAt))

theorem Weight.parts (k : Weight K) (f : Smooth brick F) (i : Dir) :
    (∫ w in brick, K w * pd i F w) = -(∫ w in brick, pd i K w * F w) := by
  have p := k.partial i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w j => by rw [k.off w j,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun w j => by rw [p.off w j,zero_mul])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=dir i)
    (p.mul_int f) (k.mul_int (f.partial i)) (k.mul_int f)
    (fun _ _ => k.smooth.differentiable (by simp) _)
    (fun _ j => f.diff (k.supp j))

theorem Weight.cancel (k : Weight K) (i : Dir) :
    ∫ w in brick, pd i K w = 0 := by
  have q := k.parts (F:=fun _ => 1) (fun _ _ => contDiffAt_const) i
  simpa [pd] using q.symm

end Ricci5.Kummer.AxisChart
