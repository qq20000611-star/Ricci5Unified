import Ricci5.KummerCliffCurve

/-! # Mixed base and fibre coefficients of the affine metric -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
open Spatial (unit)
variable [FlatShape] {v w : Spin} {i j k : Fin 4} {p : C2} {x y : Space4}

open EHBolt

def factor (v : Spin) (x : Space4) :=
  2*(1/(4*momentum (magnitude v) (encode.symm x))) * CapMetric.weight (encode.symm x).1

theorem factor_diff (h : Mark.Band v) (x : Space4) :
    DifferentiableAt ℝ (factor v) x := by
  have m : ContDiffAt ℝ ∞ (fun x => momentum (magnitude v) (encode.symm x)) x := by
    simp_rw [momentum,add_comm (magnitude _ ^ 2)]
    exact ALE.scaleSq_smooth h.pos contDiffAt_const encode.symm.contDiff.contDiffAt le_rfl
  have w := weight_smooth.contDiffAt.comp x (encode.symm.contDiff.contDiffAt.fst)
  refine (ContDiffAt.mul (n:=∞) (contDiffAt_const.mul (contDiffAt_const.div
    (contDiffAt_const.mul m) ?_)) w).differentiableAt (by simp)
  exact (mul_pos (by norm_num) (momentum_pos h.pos _)).ne'

omit [FlatShape] in
theorem factor_zero (l : magnitude v = 1) : factor v 0 = 1/2 := by
  norm_num [factor,momentum,l,fibreSquare,CapMetric.weight]

theorem mixed_coeffs (v : Spin) (x : Space4) :
    model v x 0 2 = factor v x * (x 2 * x 0 + x 3 * x 1) ∧
    model v x 0 3 = factor v x * (x 3 * x 0 - x 2 * x 1) ∧
    model v x 1 2 = -(factor v x * (x 3 * x 0 - x 2 * x 1)) ∧
    model v x 1 3 = factor v x * (x 2 * x 0 + x 3 * x 1) ∧
    model v x 3 2 = 0 := by
  have e₀ : (encode.symm x).1.re = x 0 := rfl
  have e₁ : (encode.symm x).1.im = x 1 := rfl
  have e₂ : (encode.symm x).2.re = x 2 := rfl
  have e₃ : (encode.symm x).2.im = x 3 := rfl
  simp only [model,Matrix.of_apply,canonical,Mark.affine,Mark.bil,
    Residual.bundle_apply,HermitianCoframe.pair,verticalLinear,coefficient,factor]
  generalize 1/(4*momentum (magnitude v) (encode.symm x)) = c
  simp [e₀,e₁,e₂,e₃]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

end Ricci5.Cliff
