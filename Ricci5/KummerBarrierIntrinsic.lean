import Ricci5.KummerBarrierEvolution

/-! # Pointwise scalar control on Ricci flow from a cap potential without heat kernel hypotheses -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T t C K : ℝ} {D : RealTimeInterval} {x : M} {f : M → ℝ}
  {G : MetricConnectionFamily (I:=I) (M:=M) ℝ}

variable [CompleteSpace E] {p : 0 < T}
  {S : SolutionOn (I:=I) (M:=M) (.closedOpen 0 T p)}

variable {w : ℝ → M → ℝ}

/-- Here ricciNorm from the intrinsic library denotes the square of the norm. -/
structure Potential (S : SolutionOn (I:=I) (M:=M) (.closedOpen 0 T p))
    (w : ℝ → M → ℝ) (C K : ℝ) : Prop where
  nonnegative : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ w t x
  continuous : Joint T w
  space : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ) 2 (w t)
  time : ∀ t ∈ Ioo 0 T, ∀ x, ∃ d, HasDerivAt (fun s => w s x) d t ∧
    Zone C K (w t x) (ricciNorm S t x) (d - laplacianAt (flowG S) t (w t) x)

theorem Potential.upper (v : Potential S w C K) (h : IsSolutionOn S) :
    Rate T (fun t x => S.scalar t x + 64*(C:ℝ)^2*w t x) (budget C K) := by
  have j : Joint T S.scalar := h.scalarCont
  refine ⟨j.plus v.continuous _,?_⟩
  intro t i x m
  obtain ⟨d,e,k⟩ := v.time t i x
  refine ⟨_,?_,(scalar_time h i x).add (e.const_mul _)⟩
  have c : ContMDiff I 𝓘(ℝ) 2 (fun y => S.scalar t y + 64*(C:ℝ)^2*w t y) :=
    (scalar_space S t).add (contMDiff_const.mul (v.space t i))
  have r := nonpos (G:=flowG S) (t:=t) c m
  rw [scaled (scalar_space S t) (v.space t i)] at r
  linarith only [r,k.bound]

theorem Potential.scalar_bound [CompactSpace M] (v : Potential S w C K) (h : IsSolutionOn S) :
    ∃ A, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ A :=
  absolute p (v.upper h) (lower h) v.nonnegative

end Ricci5.Barrier
