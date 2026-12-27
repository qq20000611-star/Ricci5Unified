import Ricci5.KummerBackgroundFredholm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Defs

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Evaluate a covariant derivative on arbitrary smooth local vector fields.
The scalar input of a covariant tensor is the parallel unit section. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.TensorRSNabla

namespace Ricci5.Kummer.RealGeometry
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩

theorem covGrad_local_eval (P : BackgroundScale) (s : ℕ) (T : SmoothCcTensor (smoothMetric P) 0 s)
    (x : Resolved) (u : TangentSpace realModel x)
    (V : Fin s → (y : Resolved) → TangentSpace realModel y)
    (hV : ∀ i, ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,V i y⟩ : TangentBundle realModel Resolved)) x) :
    Tensor0SSpace.eval
      (((covGrad (I:=realModel) (smoothMetric P) 0 s T).toSection x).toCLM (scalarOne x))
      (Fin.cons u (fun i => V i x)) =
    (show ℝ from mfderiv realModel 𝓘(ℝ,ℝ) (fun y =>
      Tensor0SSpace.eval ((T.toSection y).toCLM (scalarOne y)) (fun i => V i y)) x u) -
    ∑ i, Tensor0SSpace.eval ((T.toSection x).toCLM (scalarOne x))
      (Function.update (fun j => V j x) i
        ((leviCivitaConnectionOfMetric (I:=realModel) (smoothMetric P)).toFun (V i) x u)) := by
  let A : (y : Resolved) → Tensor0SSpace s realModel y :=
    fun y => (T.toSection y).toCLM (scalarOne y)
  have ha : ContMDiffAt realModel (realModel.prod 𝓘(ℝ, Tensor0SModel s ℝ R4)) ∞
      (fun y => (⟨y,A y⟩ : TotalSpace (Tensor0SModel s ℝ R4)
        (fun z : Resolved => Tensor0SSpace s realModel z))) x :=
    ContMDiffAt.clm_bundle_apply (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
      (F₁ := Tensor0SModel 0 ℝ R4) (F₂ := Tensor0SModel s ℝ R4)
      (E₁ := fun y : Resolved => Tensor0SSpace 0 realModel y)
      (E₂ := fun y : Resolved => Tensor0SSpace s realModel y)
      (IM := realModel) (IB := realModel) (b := id)
      (ϕ := fun y : Resolved => T.toSection y) (v := fun y : Resolved => scalarOne y)
      (T.toSection.contMDiff x) ((unitZeroSec (I:=realModel) (M:=Resolved)).contMDiff x)
  let D := LeviCivita (I:=realModel) (smoothMetric P)
  have e : (tensorRSCovariantDerivative realModel Resolved 0 s D
        (fun y => T.toSection y) x u).toCLM (scalarOne x) =
      tensor0SCovariantDerivative realModel Resolved s D A x u := by
    refine (tensorRSCovariantDerivative_apply realModel Resolved 0 s D T.toSection
      (unitZeroSec (I:=realModel) (M:=Resolved)) x u).trans ?_
    refine sub_eq_self.mpr ?_
    exact (congrArg (T.toSection x) (tensor0SCovariantDerivative_unitZero_eq_zero
      realModel Resolved D x u)).trans (map_zero _)
  have h := covGrad_toSection_apply_natural (I:=realModel) (smoothMetric P) 0 s T x
    (scalarOne x) (Fin.cons u (fun i => V i x))
  rw [tensorCovDerivAt_def,ContinuousLinearEquiv.symm_apply_apply] at h
  refine h.trans ?_
  change Tensor0SSpace.eval ((tensorRSCovariantDerivative realModel Resolved 0 s D
      (fun y => T.toSection y) x u).toCLM (scalarOne x)) (fun i => V i x) = _
  rw [e,tensor0SCovariantDerivative_eq_multilinear]
  exact CovariantDerivative.multilinear_apply D s (T:=A) V
    (ha.mdifferentiableAt (by simp)) (fun i => (hV i).mdifferentiableAt (by simp)) u

end Ricci5.Kummer.RealGeometry
