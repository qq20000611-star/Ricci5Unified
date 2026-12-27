import Ricci5.KummerIntrinsicFlow
import Ricci5.KummerBarrierIntrinsic
import Ricci5.FlowRegularity

/-! # Escape on a moving sample suffices for the project conclusion -/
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

variable [T2Space M] [CompactSpace M] {T C K : ℝ} {p : 0 < T}
  {S : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 T p)}
  {w : ℝ → M → ℝ}

def measured (S : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 T p)) (t : ℝ) (y : M) : ℝ :=
  LocalMetric.riemannNorm (read (S.base.metric t) y) (chartAt Space5 y y)

theorem finite_of_escape (h : IsSolutionOn S) (v : Barrier.Potential S w C K)
    {y : ℝ → M} (e : Tendsto (fun t => measured S t (y t)) (𝓝[<] T) atTop) :
    FiniteMaximalBoundedScalarOn M := by
  let b := T/2
  let U := T-b
  have i : 0 < U := by unfold U b; linarith
  have j : ∀ t ∈ Ico 0 U, t+b ∈ (RealTimeInterval.closedOpen 0 T p).regular := by
    intro t m
    change t + b ∈ Ioo 0 T
    exact ⟨add_pos_of_nonneg_of_pos m.1 (half_pos p),lt_sub_iff_add_lt.mp m.2⟩
  let g := flow h j
  have u : Tendsto (fun t => t+b) (𝓝[<] U) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have q : Tendsto (fun t => t+b) (𝓝 U) (𝓝 (U+b)) :=
        (continuous_id.add continuous_const).tendsto U
      rw [show U+b=T from sub_add_cancel _ _] at q
      exact q.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t mt
      exact lt_sub_iff_add_lt.mp (show t < T-b from mt)
  have m : Tendsto g.peak (𝓝[<] U) atTop := by
    apply tendsto_atTop_mono' _ _ (e.comp u)
    filter_upwards [Ico_mem_nhdsLT i] with t r
    exact le_csSup (isCompact_range (g.continuous_riemannNorm_slice r)).bddAbove
      (mem_range_self (f:=g.riemannNorm t) (y (t+b)))
  obtain ⟨A,a⟩ := v.scalar_bound h
  have : Nonempty M := ⟨y 0⟩
  refine CurvatureConclusion.finite_maximal (g:=g) (B:=A)
    ⟨?_,m,no_continuous_curvature_extension i m⟩ i
  intro t l x
  rw [flow_scalar]
  have r : t+b ∈ Ioo 0 T := j t l
  exact a _ (Ioo_subset_Ico_self r) x

end Ricci5.Intrinsic
