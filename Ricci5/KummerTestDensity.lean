import Ricci5.KummerTestEquiv
import Ricci5.KummerSourceInclusion
import Ricci5.KummerAllChartsUniform
import Ricci5.KummerWeightUniform

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Equality of the two norms on the closure of smooth data.
Local regularity with any extra positive fraction of a derivative
suffices for membership in this closure. Its bound need not be uniform. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

open Localize
namespace TestSource
variable {P : BackgroundScale} {ν α β : ℝ}
    {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

def ofSmooth (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    Covector P →ₗ[ℝ] TestSource P ν α :=
  (ApproxSource.tests P lo ha hb).toLinearMap.comp (ApproxSource.ofSmooth lo ha hb)

@[simp] theorem toForm_ofSmooth (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u : Covector P) :
    toForm (ofSmooth lo ha hb u) = readForm u := rfl

@[simp] theorem norm_ofSmooth (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u : Covector P) :
    ‖ofSmooth lo ha hb u‖ = sourceSize P lo ha hb (read_smooth u) := by
  apply le_antisymm
  · exact (norm_le_iff _).mpr ((sourceSize_tests lo ha hb u).mp le_rfl)
  · exact (sourceSize_tests lo ha hb u).mpr (ofSmooth lo ha hb u).bound

def smoothClosure (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    Submodule ℝ (TestSource P ν α) :=
  (LinearMap.range (ofSmooth (P:=P) lo ha hb)).topologicalClosure

theorem norm_eq_of_mem (cov : TestCover P) {f : TestSource P ν α}
    (h : f ∈ smoothClosure P lo ha hb) :
    ‖(ApproxSource.equivalence cov lo ha hb).symm f‖ = ‖f‖ := by
  let T := (ApproxSource.equivalence cov lo ha hb).symm
  have hclosed : IsClosed {z : TestSource P ν α | ‖T z‖ = ‖z‖} :=
    isClosed_eq T.continuous.norm continuous_norm
  suffices inc : (LinearMap.range (ofSmooth (P:=P) lo ha hb) : Set (TestSource P ν α)) ⊆
      {z : TestSource P ν α | ‖T z‖ = ‖z‖} from closure_minimal inc hclosed h
  rintro _ ⟨u,rfl⟩
  have eq : T (ofSmooth lo ha hb u) = ApproxSource.ofSmooth lo ha hb u :=
    (ApproxSource.equivalence cov lo ha hb).symm_apply_apply _
  change ‖T (ofSmooth lo ha hb u)‖ = ‖ofSmooth lo ha hb u‖
  rw [eq,ApproxSource.norm_ofSmooth,norm_ofSmooth]

theorem smoothing_tendsto (lo : 0 < ν) (ha : 0 < α) (hab : α < β) (hb : β < 1)
    (f : TestSource P ν α) (D : Smoothing (toForm f) β) :
    Tendsto (fun n => ofSmooth lo ha (hab.trans hb) (D.covector P n)) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [D.weight_uniform P ν (ha.trans hab) hb (half_pos he),
    D.charts_uniform P lo ha hab hb _ (half_pos he)] with n w c
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [norm_le_iff,map_sub,toForm_ofSmooth,D.read_covector]
  exact ⟨(half_pos he).le,w,c⟩

theorem mem_of_holder (lo : 0 < ν) (ha : 0 < α) (hab : α < β) (hb : β < 1)
    {f : TestSource P ν α} (h : LocallyHolder (toForm f) β) :
    f ∈ smoothClosure P lo ha (hab.trans hb) := by
  obtain ⟨D⟩ := h.smoothing (ha.trans hab)
  exact mem_closure_of_tendsto (smoothing_tendsto lo ha hab hb f D)
    (Eventually.of_forall fun n => LinearMap.mem_range_self _ (D.covector P n))

theorem lower_mem (cov : TestCover P) (lo : 0 < ν) (ha : 0 < α)
    (hab : α < β) (hb : β < 1) (f : TestSource P ν β) :
    lower P ν ha hab f ∈ smoothClosure P lo ha (hab.trans hb) :=
  mem_of_holder lo ha hab hb (cov.locallyHolder (ha.trans hab) hb f.charts)

end TestSource
end Ricci5.Kummer.RealGeometry
