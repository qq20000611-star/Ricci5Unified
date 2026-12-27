import Ricci5.KummerB3Density
import Ricci5.KummerB3CompactGraph

/-! # Marked cohomology and the first variation of each graph entry -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

/-- The reference space is taken at the observation point. In particular
the fixed basis is represented by its harmonic representatives there. -/
structure Marking (μ : Measure X) (H ι κ : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  F : FormSpace μ H
  D : Calculus μ
  Y : Hyper X
  e : ι → H
  k : κ → H
  closedE : ∀ i, e i ∈ (F.exacts D)ᗮ
  closedK : ∀ j, k j ∈ (F.exacts D)ᗮ
  p : Matrix ι κ ℝ
  A : ι → H
  B : κ → H
  plus : ι → Positive Y D
  minus : κ → Negative Y
  positive : ∀ i, F.val (A i) =ᵐ[μ] fun x => rightQuaternion ((plus i).a x)
  negative : ∀ j, F.val (B j) =ᵐ[μ] fun x => quaternionMatrix ((minus j).b x)

/-- Hodge representatives along a smooth path, in the fixed marking. -/
structure PeriodPath (m : Marking μ H ι κ) extends MetricPath m.F where
  u : ℝ → Matrix ι κ ℝ
  P : ι → ℝ → H
  N : κ → ℝ → H
  period : Germ (m.F.exacts m.D) m.e m.k G u P N 0
  graph : u 0 = m.p
  plus : (fun i => P i 0) = m.A
  minus : (fun j => N j 0) = m.B

namespace Marking
variable (m : Marking μ H ι κ)

def test (i : ι) (j : κ) (x : X) := (m.plus i).test (m.minus j) x

def integrand (U : X → Mat) (i : ι) (j : κ) (x : X) :=
  tensorPair (U x) (m.test i j x).field.val

def variation (U : X → Mat) : Matrix ι κ ℝ :=
  .of fun i j => (-1/2:ℝ)*(∫ x, m.integrand U i j x ∂μ)

variable {m} {L : End H} {U : X → Mat}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem acts_pair (e : m.F.Acts L U) (h : ∀ x, (U x)ᵀ = U x) (i : ι) (j : κ) :
    (fun x => pair (m.F.val (L (m.A i)) x) (m.F.val (m.B j) x)) =ᵐ[μ] m.integrand U i j := by
  filter_upwards [e (m.A i),m.positive i,m.negative j] with x a b c
  simp only [a,b,c]
  exact contraction (positive_quaternion _).1 (negative_quaternion _).1 (h x)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem read (e : m.F.Acts L U) (h : ∀ x, (U x)ᵀ = U x) :
    probe L m.A m.B = m.variation U := by
  ext i j
  rw [probe,variation,of_apply,of_apply,m.F.eval,integral_congr_ae (m.acts_pair e h i j)]

end Marking

namespace PeriodPath
variable {m : Marking μ H ι κ} (q : PeriodPath m)

include q in
theorem frame : Frame (m.F.exacts m.D) m.e m.k 1 m.p m.A m.B := by
  have r := (show ∀ᶠ s in 𝓝 0, Frame (m.F.exacts m.D) m.e m.k (q.G s) (q.u s)
    (fun i => q.P i s) (fun j => q.N j s) from q.period).self_of_nhds
  rwa [q.center,q.graph,q.plus,q.minus] at r

theorem symmetric (x) : (q.U 0 x)ᵀ = q.U 0 x := (q.sym.self_of_nhds x).2

theorem integrable (i j) : Integrable (m.integrand (q.U 0) i j) μ :=
  (m.F.integrable _ _).congr (m.acts_pair q.acts q.symmetric i j)

theorem trace_cancel (i j) :
    ⟪deriv q.G 0 (m.A i),m.B j⟫ = -(∫ x, m.integrand (q.U 0) i j x ∂μ) := by
  rw [m.F.eval,← integral_neg]
  apply integral_congr_ae
  filter_upwards [q.first (m.A i),m.positive i,m.negative j] with x a b c
  simp only [a,b,c,pair,tensor_sub]
  rw [tensor_swap (_ • _),Forms.pair_smul,tensor_swap (quaternionMatrix _),
    orthogonal (positive_quaternion _) (negative_quaternion _)]
  have hh := contraction (positive_quaternion ((m.plus i).a x)).1
    (negative_quaternion ((m.minus j).b x)).1 (q.symmetric x)
  change (_ - _) / 2 = -tensorPair (q.U 0 x)
    (J (rightQuaternion ((m.plus i).a x)) (quaternionMatrix ((m.minus j).b x)))
  rw [← hh,pair]
  ring

/-- (4) for a general velocity, including one with nonzero trace. -/
theorem differential (i j) :
    HasDerivAt (fun t => q.u t i j) (m.variation (q.U 0) i j) 0 := by
  have h := q.period.at_center q.center q.dG.self_of_nhds.hasDerivAt i j
  apply h.congr_deriv
  rw [show q.P i 0 = _ from congrFun q.plus i,show q.N j 0 = _ from congrFun q.minus j,
    q.trace_cancel i j,Marking.variation,of_apply]
  ring

end PeriodPath
end Ricci5.Kummer.Projection.Tensor
