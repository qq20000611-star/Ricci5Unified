import Ricci5.KummerB2FrameRead
import Ricci5.KummerB2Pull
import Ricci5.KummerPatchGrad

/-! # Overlap formulas obtained from the manifold chain rule -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Metric (ball)
variable [FlatShape] {Ω ι : Type*} {ref : Metric}
open Matrix
namespace MetricAtlas
variable (a : MetricAtlas Ω ι ref)

open Schauder.SecondOrder.Change
open EHMaximum.RealChart (ax)
variable {w : Ω} {i k : ι} {x : X} {F : X → X}


omit [FlatShape] in
private theorem expansion (h : ContDiffAt ℝ ∞ F x) (j : IX) :
    fderiv ℝ F x (ax j) = ∑ l : IX, jac F x l j • ax l := by
  funext l
  simp only [Finset.sum_apply,Pi.smul_apply,EHMaximum.RealChart.ax,Pi.single_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [jac,partialDeriv,fderiv_apply (h.differentiableAt (by simp))]
  rfl

theorem change_vector (hy : F x ∈ ball 0 a.R) (h : ContDiffAt ℝ ∞ F x)
    (e : (a.chart w i : X → Resolved) =ᶠ[𝓝 x] (a.chart w k) ∘ F) (j : IX) :
    @Eq R4 (a.vector w i x j) (∑ l : IX, jac F x l j • a.vector w k (F x) l :
      TangentSpace realModel (a.chart w k (F x))) := by
  obtain ⟨Y,t⟩ := a.site w k (F x) hy
  have d := mfderiv_comp x (t.self_of_nhds.diff)
    (h.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at d
  have r : @Eq (X →L[ℝ] R4) (mfderiv 𝓘(ℝ,X) realModel (a.chart w i) x)
      (mfderiv 𝓘(ℝ,X) realModel ((a.chart w k) ∘ F) x) := e.mfderiv_eq
  have v : @Eq R4 (a.vector w i x j)
      (mfderiv 𝓘(ℝ,X) realModel (a.chart w k) (F x) (fderiv ℝ F x (ax j))) :=
    (DFunLike.congr_fun r (ax j)).trans (DFunLike.congr_fun d (ax j))
  let B : X →L[ℝ] TangentSpace realModel (a.chart w k (F x)) :=
    mfderiv 𝓘(ℝ,X) realModel (a.chart w k) (F x)
  have t : B (fderiv ℝ F x (ax j)) = ∑ l : IX, jac F x l j • B (ax l) := by
    rw [expansion h,map_sum]
    simp_rw [map_smul]
  exact v.trans t

theorem change_form (hx : x ∈ ball 0 a.R) (hy : F x ∈ ball 0 a.R)
    (h : ContDiffAt ℝ ∞ F x) (e : (a.chart w i : X → Resolved) =ᶠ[𝓝 x] (a.chart w k) ∘ F)
    (u : Section ref) :
    a.s w i • a.read w i u x = pullForm F (a.s w k • a.read w k u) x := by
  funext j
  change a.s w i * a.read w i u x j = ∑ l, jac F x l j * (a.s w k * a.read w k u (F x) l)
  rw [a.eval_eq w i x hx]
  have r := a.change_vector hy h e j
  have q : a.chart w i x = a.chart w k (F x) := e.eq_of_nhds
  have z := congrArg₂ (fun (y : Resolved) (v : R4) => readReal u y v) q r
  exact z.trans (by
    simp_rw [map_sum,map_smul,smul_eq_mul,a.eval_eq w k (F x) hy])

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

