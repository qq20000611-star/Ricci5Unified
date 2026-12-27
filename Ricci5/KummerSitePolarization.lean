import Ricci5.KummerPatchCalculus

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recovery of actual metric and covector change laws from the
quadratic and linear pairings of chart tangent vectors. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change

theorem site_jac_column {F : E → E} {x : E} (hd : DifferentiableAt ℝ F x) (i : I) :
    fderiv ℝ F x (Pi.single i 1) = fun a => jac F x a i := by
  funext a
  have ha := (hasFDerivAt_apply (𝕜 := ℝ) a (F x)).comp x hd.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L (Pi.single i 1)) ha.fderiv.symm

theorem metric_of_energy {G H : Square} {F : E → E} {x : E}
    (g : G.PosDef) (h : H.PosDef) (hd : DifferentiableAt ℝ F x)
    (e : ∀ v : E, v ⬝ᵥ (G *ᵥ v) = fderiv ℝ F x v ⬝ᵥ (H *ᵥ fderiv ℝ F x v)) :
    G = (jac F x)ᵀ * H * jac F x := by
  let B := (jac F x)ᵀ * H * jac F x
  have ht : Hᵀ = H := by ext i j; exact LocalMetric.real_metric_symm h j i
  have bt : Bᵀ = B := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, ht, Matrix.mul_assoc]
  let a : I → E := fun i => Pi.single i 1
  have left (i j : I) : a i ⬝ᵥ (G *ᵥ a j) = G i j := by
    rw [show a i = Pi.single i 1 from rfl, single_dotProduct, one_mul]
    exact congrFun (Matrix.mulVec_single_one G j) i
  have right (i j : I) :
      fderiv ℝ F x (a i) ⬝ᵥ (H *ᵥ fderiv ℝ F x (a j)) = B i j := by
    unfold a B
    rw [site_jac_column hd, site_jac_column hd, Matrix.mul_assoc]
    rfl
  ext i j
  have Eij := e (a i + a j)
  simp only [map_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, left, right] at Eij
  have Eii := e (a i)
  have Ejj := e (a j)
  rw [left,right] at Eii Ejj
  have sy : B j i = B i j := congrArg (fun M : Square => M i j) bt
  change G i j = B i j
  linarith only [Eij, Eii, Ejj, sy, LocalMetric.real_metric_symm g j i]

theorem form_of_pair {u v : E} {F : E → E} {x : E}
    (hd : DifferentiableAt ℝ F x) (e : ∀ w : E, u ⬝ᵥ w = v ⬝ᵥ fderiv ℝ F x w) :
    u = (jac F x)ᵀ *ᵥ v := by
  funext i
  have d := e (Pi.single i 1)
  rw [dotProduct_single, mul_one, site_jac_column hd, dotProduct_comm] at d
  exact d

end Ricci5.Kummer.RealGeometry

