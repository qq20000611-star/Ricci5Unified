import Ricci5.KummerTotalMetricNorm
import Ricci5.KummerWorldEndpoint

/-! # Excluding even a late-time intrinsic extension by metric equality alone -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TotalMetric

set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold
local notation "𝓘₅" => 𝓘(ℝ,Space5)
open Intrinsic (axis back)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘₅ ∞ M]
  {T t : ℝ} {p q x : M} {z : Space5}

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
variable [T2Space M] {D : RealTimeInterval} (S : SolutionOn (I:=𝓘₅) (M:=M) D)

theorem maximal [CompactSpace M] [Nonempty M] (h : 0 < T)
    (v : Tendsto (fun t => sSup (range (curvature S t))) (𝓝[<] T) atTop) :
    ¬ ∃ (U : ℝ) (d : T < U) (R : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 U (h.trans d))),
      IsSolutionOn R ∧ R.base.metric =ᶠ[𝓝[<] T] S.base.metric := by
  rintro ⟨U,d,R,u,e⟩
  obtain ⟨b,j,k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp e
  obtain ⟨a,ha,r⟩ := exists_between (max_lt h j)
  have s := (max_lt_iff.mp ha).1
  have q := (max_lt_iff.mp ha).2
  have i : ∀ t ∈ Ico 0 (U-a), t+a ∈ (RealTimeInterval.closedOpen 0 U (h.trans d)).regular :=
    fun t m => ⟨add_pos_of_nonneg_of_pos m.1 s,lt_sub_iff_add_lt.mp m.2⟩
  have w := v.comp (World.tendsto_shift a T)
  refine no_continuous_curvature_extension (q:=fun t => curvature S (t+a)) (sub_pos.mpr r) w
    ⟨_,(Intrinsic.flow u i).continuousOn_riemannNorm_slab (sub_lt_sub_right d a),?_⟩
  intro t m x
  have l : R.base.metric (t+a) = S.base.metric (t+a) :=
    k ⟨q.trans_le (le_add_of_nonneg_left m.1),lt_sub_iff_add_lt.mp m.2⟩
  change LocalMetric.riemannNorm (Intrinsic.read (R.base.metric (t+a)) x) (chartAt Space5 x x) = _
  rw [l]
  exact TotalRm.point _ _

end Ricci5.TotalMetric
