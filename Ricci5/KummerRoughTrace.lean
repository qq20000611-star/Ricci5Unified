import Ricci5.KummerRoughTraceBasis
import Ricci5.KummerRoughTraceLinear
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The rough Laplacian of an intrinsic Kummer covector evaluated in
an arbitrary frame is the inverse Gram contraction of its Hessian. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace Ricci5.Kummer.RealGeometry
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩

open DifferentialGeometry.Analysis.Elliptic

theorem read_rough_orthonormal (P : BackgroundScale) (T : Covector P) (x : Resolved)
    (v : TangentSpace realModel x) :
    readReal (rough P T) x v =
      ∑ i : Fin (Module.finrank ℝ R4), readSecond P T x
        (smoothOrthoFrame (I:=realModel) (smoothMetric P) x i x)
        (smoothOrthoFrame (I:=realModel) (smoothMetric P) x i x) v := by
  let g := smoothMetric P
  let e := smoothOrthoFrame (I:=realModel) g x
  let H := fun i => tensorSecondCovDeriv (I:=realModel) g 0 1 (e i) (e i)
    (fun z : Resolved => T.toSection z) x
  have he : (rough P T).toSection x = ∑ i, H i := by
    unfold rough
    rw [rawTensorConnLapSmooth_toSection_apply, rawTensorConnLap_eq_frame_trace_secondCovDeriv]
  have h : ((rough P T).toSection x).toCLM (scalarOne x) =
      ∑ i, (H i).toCLM (scalarOne x) := by
    rw [he]
    exact sum_apply Finset.univ
      (fun i => (H i).toCLM) (scalarOne x)
  change Tensor0SSpace.eval (((rough P T).toSection x).toCLM (scalarOne x))
    (fun _ : Fin 1 => v) = _
  rw [h, Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval (I:=realModel) g 1 T
    (X:=e i) (Y:=e i) (smoothOrthoFrame_smooth (I:=realModel) g x i)
    (smoothOrthoFrame_smooth (I:=realModel) g x i) x (fun _ => v)).symm

theorem read_rough_trace (P : BackgroundScale) (T : Covector P) (x : Resolved)
    (b : Fin 4 → TangentSpace realModel x) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.PosDef) (hb : ∀ i k, (smoothMetric P).inner x (b i) (b k) = A i k)
    (v : TangentSpace realModel x) :
    readReal (rough P T) x v = ∑ i, ∑ k, A⁻¹ i k * readSecond P T x (b i) (b k) v := by
  rw [read_rough_orthonormal]
  exact trace_in_moving_frame P x b A hA hb
    (((covGrad (I:=realModel) (smoothMetric P) 0 2
      (covGrad (I:=realModel) (smoothMetric P) 0 1 T)).toSection x).toCLM (scalarOne x)) v

end Ricci5.Kummer.RealGeometry
