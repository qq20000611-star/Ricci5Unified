import Ricci5.KummerRoughFrame
import Mathlib.Analysis.Calculus.Deriv.Mul

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Differentiate a local pullback identity in the moving parameter.
The chart Jacobian and the two normalization factors remain fixed. -/
open Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

theorem pull_derivative {G H : ℝ → Square} {D L J : Square} {a b t : ℝ}
    (dg : ∀ i j, HasDerivAt (fun c => G c i j) (D i j) t)
    (dh : ∀ i j, HasDerivAt (fun c => H c i j) (L i j) t)
    (e : ∀ᶠ c in 𝓝 t, a • G c = Jᵀ * (b • H c) * J) :
    a • D = Jᵀ * (b • L) * J := by
  ext i j
  have left : HasDerivAt (fun c => (a • G c) i j) ((a • D) i j) t :=
    (dg i j).const_mul a
  have right : HasDerivAt (fun c => (Jᵀ * (b • H c) * J) i j)
      ((Jᵀ * (b • L) * J) i j) t := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _ =>
      (HasDerivAt.fun_sum (u:=Finset.univ) fun l _ =>
        ((dh l k).const_mul b).const_mul (J l i)).mul_const (J k j)
  exact left.unique (right.congr_of_eventuallyEq
    (e.mono fun _ he => congrArg (fun M : Square => M i j) he))

end Ricci5.Kummer.RealGeometry
