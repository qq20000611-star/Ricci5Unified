import Ricci5.KummerIntrinsicOverlap

/-! # Joint spacetime smoothness in the preferred unrotated coordinates -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open Bundle Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Matrix
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M]

open DifferentialGeometry.Geometry.Connection
variable [T2Space M] {D : RealTimeInterval}
  {S : SolutionOn (I:=𝓘₅) (M:=M) D} {t : ℝ} {z x : Space5}

omit [T2Space M] in
theorem frame_value (p y : M) (m : y ∈ (chartAt Space5 p).source) (i : Index5) :
    (trivializationAt Space5 (TangentSpace 𝓘₅) p).localFrame (Pi.basisFun ℝ Index5) i y =
      back p y (axis i) := by
  have v := base p m
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ v]
  rw [back,Trivialization.symmL_apply _ v]
  simp only [Trivialization.basisAt,Module.Basis.map_apply,Pi.basisFun_apply,axis]
  rfl

omit [T2Space M] in
theorem inverse_chart (p : M) (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ,ℝ × Space5) (𝓘(ℝ,ℝ).prod 𝓘₅) ∞
      (fun q : ℝ × Space5 => (q.1,(chartAt Space5 p).symm q.2))
      (s ×ˢ (chartAt Space5 p).target) := by
  have d := contMDiffOn_extChartAt_symm (I:=𝓘₅) (n:=∞) p
  rw [ext_target] at d
  exact (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn.prodMk
    (d.comp (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn (fun _ v => v.2))

theorem joint (h : IsSolutionOn S) (p : M) (i j : Index5) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Space5 => read (S.base.metric q.1) p q.2 i j)
      (D.regular ×ˢ (chartAt Space5 p).target) := by
  let e := trivializationAt Space5 (TangentSpace 𝓘₅) p
  let b := Pi.basisFun ℝ Index5
  have f := h.smoothMetric.frameCompSmooth _ (e.isLocalFrameOn_localFrame_baseSet 𝓘₅ ∞ b) i j
  have k := f.comp (inverse_chart p D.regular) (fun _ m =>
    ⟨m.1,base p ((chartAt Space5 p).map_target m.2)⟩)
  apply k.contDiffOn.congr
  intro q m
  have r := (chartAt Space5 p).map_target m.2
  simp only [Function.comp_apply,read_eq,e,b,frame_value _ _ r]
  rfl

end Ricci5.Intrinsic
