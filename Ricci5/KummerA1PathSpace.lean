import Ricci5.KummerA1AxialPath
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue

/-! # Passing from jointly smooth fields to continuous paths -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Set Y} {K : Set P} {f : Y → P → V} {z : Y} 


def asPath (K : Set P) (f : Y → P → V) (z : Y) : C(K,V) :=
  ContinuousMap.mkD (fun w : K => f z w) 0

theorem Joint.path_spec (j : Joint D K f) (u : z ∈ D) (w : K) :
    asPath K f z w = f z w :=
  ContinuousMap.mkD_apply_of_continuous (continuousOn_iff_continuous_domRestrict.mp (j.cont u))

theorem Joint.path_cont (j : Joint D K f) : ContinuousOn (asPath K f) D := by
  let g : C(D × K,V) := ⟨fun x => f x.1 x.2,by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have r : Continuous (fun y : D × K => ((y.1:Y),(y.2:P))) := by fun_prop
    exact (j _ x.1.prop _ x.2.prop).continuousAt.comp
      (f:=fun y : D × K => ((y.1:Y),(y.2:P))) (r.continuousAt (x:=x))⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have h : D.domRestrict (asPath K f) = g.curry := by
    funext x
    exact ContinuousMap.ext fun w => j.path_spec x.prop w
  rw [h]
  exact g.curry.continuous

variable [CompactSpace K]

def boundApply : C(K,Y →L[ℝ] V) →L[ℝ] Y →L[ℝ] C(K,V) := by
  let e := fun (A : C(K,Y →L[ℝ] V)) (x : Y) =>
    (ContinuousLinearMap.apply ℝ V x).compLeftContinuous ℝ K A
  let l : C(K,Y →L[ℝ] V) →ₗ[ℝ] Y →ₗ[ℝ] C(K,V) := LinearMap.mk₂ ℝ e
    (fun _ _ _ => by unfold e; rw [map_add])
    (fun _ _ _ => by unfold e; rw [map_smul])
    (fun A u v => ContinuousMap.ext (fun w => (A w).map_add u v))
    (fun c A u => ContinuousMap.ext (fun w => (A w).map_smul c u))
  refine LinearMap.mkContinuous₂ (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ)
    (E:=C(K,Y →L[ℝ] V)) (F:=Y) (G:=C(K,V)) l 1 (fun A x => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact ((A t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg _))

omit [NormedSpace ℝ P] in
@[simp] theorem boundApply_eval (A : C(K,Y →L[ℝ] V)) (x : Y) (w : K) :
    boundApply A x w = A w x := rfl

end Ricci5.Kummer.AxisChart
