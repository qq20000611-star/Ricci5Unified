import Ricci5.KummerIntrinsicJoint
import Ricci5.KummerIntrinsicVariation

/-! # Conversion of an interior time strip to the exact ChartRicciFlow of the project -/
set_option maxHeartbeats 180000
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

variable {U b : ℝ}

theorem shift {f : ℝ × Space5 → ℝ} {s : Set ℝ} {V : Set Space5}
    (k : ContDiffOn ℝ ∞ f (s ×ˢ V)) (j : ∀ t ∈ Ico 0 U, t+b ∈ s) :
    ContDiffOn ℝ ∞ (fun u : ℝ × Space5 => f (u.1+b,u.2)) (Ico 0 U ×ˢ V) := by
  have l : ContDiff ℝ ∞ (fun u : ℝ × Space5 => (u.1+b,u.2)) := by fun_prop
  exact k.comp l.contDiffOn (fun _ m => ⟨j _ m.1,m.2⟩)

/-- No initial regularity at the left boundary of D is needed. -/
def flow (h : IsSolutionOn S) (j : ∀ t ∈ Ico 0 U, t+b ∈ D.regular) :
    ChartRicciFlow M U where
  metric p t := read (S.base.metric (t+b)) p
  smooth p i k := shift (joint h p i k) j
  positive p _ _ _ m := read_pos _ p m
  overlap p q t _ y r s i k := overlap _ r s i k
  evolution p t w x m i k := by
    have v := (read_time h (j _ w) p m i k).comp t ((hasDerivAt_id' t).add_const b)
    rw [mul_one] at v
    exact v.hasDerivWithinAt

theorem flow_scalar (h : IsSolutionOn S) (j : ∀ t ∈ Ico 0 U, t+b ∈ D.regular)
    (t : ℝ) (y : M) : (flow h j).scalar t y = S.scalar (t+b) y := by
  let P := chartAt Space5 y
  have i := mem_chart_target Space5 y
  have m := change (S.base.metric (t+b)) y i
  have l : align (align.symm (P y)) ∈ (extChartAt 𝓘₅ y).target := by
    rw [ContinuousLinearEquiv.apply_symm_apply,ext_target]
    exact i
  refine m.scalar.trans ((scalar y S (t+b) l).trans ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply,ext_symm,P.left_inv (mem_chart_source _ _)]

end Ricci5.Intrinsic
