import Ricci5.KummerIntrinsicRead

/-! # Metric change between the two frames as a germ of genuine C² metrics -/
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

variable (g : SmoothRiemannianMetric 𝓘₅ M) (p : M)

theorem tile_reg {x : Space5} (m : align x ∈ (chartAt Space5 p).target) :
    LocalMetric.RegularAt (tile g p) x := by
  have v := align.continuous.continuousAt.eventually ((chartAt Space5 p).open_target.eventually_mem m)
  refine ⟨v.mono fun _ h => tile_pos _ _ h,?_⟩
  intro i j
  rw [component]
  have d := chartGramOnE_contDiffOn g p (order i) (order j)
  rw [ext_target] at d
  exact ((d.contDiffAt ((chartAt Space5 p).open_target.mem_nhds m)).comp x
    align.contDiff.contDiffAt).of_le (by simp)

theorem read_reg {x : Space5} (m : x ∈ (chartAt Space5 p).target) :
    LocalMetric.RegularAt (read g p) x := by
  refine ⟨((chartAt Space5 p).open_target.eventually_mem m).mono fun _ h => read_pos _ _ h,?_⟩
  intro i j
  have r := tile_reg g p (x:=align.symm x) (by rwa [ContinuousLinearEquiv.apply_symm_apply])
  simp only [read,convert_entry]
  apply ContDiffAt.sum
  intro k _
  apply ContDiffAt.sum
  intro l _
  exact (contDiffAt_const.mul ((r.smooth k l).comp x
    align.symm.contDiff.contDiffAt)).mul contDiffAt_const

theorem change {x : Space5} (m : x ∈ (chartAt Space5 p).target) :
    LocalMetric.MetricChangeAt (read g p) (tile g p) align.symm x := by
  refine ⟨read_reg _ _ m,tile_reg g p (by rwa [ContinuousLinearEquiv.apply_symm_apply]),
    align.symm.contDiff.contDiffAt,Eventually.of_forall ?_⟩
  intro y
  simp only [J_eq]
  rfl

end Ricci5.Intrinsic
