import Ricci5.KummerCovDiffLocal
import Ricci5.KummerRoughTraceDef

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Leibniz formulas for the components of the first two covariant
derivatives of an intrinsic one-form. The fields need only be smooth
at the evaluation point, so one may use fields defined in a chart. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace Ricci5.Kummer.RealGeometry
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩

theorem readFirst_eq (P : BackgroundScale) (T : Covector P) (x : Resolved)
    (u : TangentSpace realModel x) (V : (y : Resolved) → TangentSpace realModel y)
    (hV : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,V y⟩ : TangentBundle realModel Resolved)) x) :
    readFirst P T x u (V x) =
      (show ℝ from mfderiv realModel 𝓘(ℝ,ℝ) (fun y => readReal T y (V y)) x u) -
      readReal T x ((leviCivitaConnectionOfMetric (I:=realModel) (smoothMetric P)).toFun V x u) := by
  have h := covGrad_local_eval P 1 T x u (fun _ => V) (fun _ => hV)
  have one (v : TangentSpace realModel x) :
      Function.update (fun _ : Fin 1 => V x) 0 v = (fun _ => v) := by
    funext i
    fin_cases i
    exact Function.update_self _ _ _
  rw [Fin.sum_univ_one,one] at h
  exact h

private def pairFields (V W : (y : Resolved) → TangentSpace realModel y) :
    Fin 2 → (y : Resolved) → TangentSpace realModel y :=
  Fin.cons V (fun _ : Fin 1 => W)

private theorem pairFields_at (V W : (y : Resolved) → TangentSpace realModel y) (x : Resolved) :
    (fun i => pairFields V W i x) = Fin.cons (V x) (fun _ : Fin 1 => W x) := by
  funext i
  fin_cases i <;> rfl

private theorem pairFields_smooth (x : Resolved) (V W : (y : Resolved) → TangentSpace realModel y)
    (hV : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,V y⟩ : TangentBundle realModel Resolved)) x)
    (hW : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,W y⟩ : TangentBundle realModel Resolved)) x) (i : Fin 2) :
    ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,pairFields V W i y⟩ : TangentBundle realModel Resolved)) x := by
  fin_cases i
  · exact hV
  · exact hW

theorem readFirst_smooth (P : BackgroundScale) (T : Covector P)
    (x : Resolved) (V W : (y : Resolved) → TangentSpace realModel y)
    (hV : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,V y⟩ : TangentBundle realModel Resolved)) x)
    (hW : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,W y⟩ : TangentBundle realModel Resolved)) x) :
    ContMDiffAt realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞)
      (fun y => readFirst P T y (V y) (W y)) x := by
  let U := covGrad (I:=realModel) (smoothMetric P) 0 1 T
  have h := tensorRS_eval_contMDiffAt (I:=realModel) (M:=Resolved) (r:=0) (s:=2)
    (fun y => U.toSection y) (fun y => unitZeroSec (I:=realModel) y) (pairFields V W) x
    (U.toSection.contMDiff x) ((unitZeroSec (I:=realModel) (M:=Resolved)).contMDiff x)
    (pairFields_smooth x V W hV hW)
  simp only [pairFields_at] at h
  exact h

theorem readSecond_eq (P : BackgroundScale) (T : Covector P) (x : Resolved)
    (u : TangentSpace realModel x) (V W : (y : Resolved) → TangentSpace realModel y)
    (hV : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,V y⟩ : TangentBundle realModel Resolved)) x)
    (hW : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,W y⟩ : TangentBundle realModel Resolved)) x) :
    readSecond P T x u (V x) (W x) =
      (show ℝ from mfderiv realModel 𝓘(ℝ,ℝ) (fun y => readFirst P T y (V y) (W y)) x u) -
      readFirst P T x ((leviCivitaConnectionOfMetric (I:=realModel) (smoothMetric P)).toFun V x u)
        (W x) -
      readFirst P T x (V x)
        ((leviCivitaConnectionOfMetric (I:=realModel) (smoothMetric P)).toFun W x u) := by
  have h := covGrad_local_eval P 2 (covGrad (I:=realModel) (smoothMetric P) 0 1 T)
    x u (pairFields V W) (pairFields_smooth x V W hV hW)
  have right (v : TangentSpace realModel x) :
      Function.update (Fin.cons (V x) (fun _ : Fin 1 => W x) : Fin 2 → TangentSpace realModel x) 1 v =
        (Fin.cons (V x) (fun _ : Fin 1 => v) : Fin 2 → TangentSpace realModel x) := by
    funext i
    fin_cases i
    · exact Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _
    · exact Function.update_self _ _ _
  let U := covGrad (I:=realModel) (smoothMetric P) 0 1 T
  have comp : (fun y => Tensor0SSpace.eval ((U.toSection y).toCLM (scalarOne y))
      (fun i => pairFields V W i y)) = (fun y => readFirst P T y (V y) (W y)) := by
    funext y
    rw [pairFields_at]
    rfl
  rw [comp] at h
  simp only [pairFields_at,Fin.sum_univ_two,Fin.update_cons_zero,right] at h
  rw [← sub_add_eq_sub_sub]
  exact h

end Ricci5.Kummer.RealGeometry
