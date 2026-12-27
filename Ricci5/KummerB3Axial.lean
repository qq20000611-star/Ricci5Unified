import Ricci5.KummerB3Marking

/-! # The TT and Ricci-flat identities give the full axial Hessian -/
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

variable {m : Marking μ H ι κ} {q : PeriodPath m}
/-- Material differentiation is taken in the marking transported by β.
The two product fields in Regular are read using the parallel positive
frame, once its covariant derivative has been proved to vanish. -/
structure AxialJet (q : PeriodPath m) where
  S : ∀ x, TTFlat (m.Y.R x)
  velocity : ∀ x, (S x).data.val = q.U 0 x
  traceZero : q.Traceless
  smooth : ∀ i, (∀ x j, ((m.plus i).q x).d j = 0) →
    Forms.Regular m.D (fun x => (S x).act ((m.plus i).a x))

theorem PeriodPath.second_symmetric (p : PeriodPath m) (x : X) :
    (p.second x)ᵀ = p.second x := by
  have e : (p.W x)ᵀ = p.W x := by
    ext i j
    have k : (fun r => p.U r x i j) =ᶠ[𝓝 0] (fun r => p.U r x j i) :=
      p.sym.mono fun _ s => congrFun (congrFun (s x).2 j) i
    exact ((entry_derivative (p.accel x) j i).congr_of_eventuallyEq k).unique
      (entry_derivative (p.accel x) i j)
  rw [MetricPath.second,transpose_sub,transpose_mul,p.symmetric,e]

theorem PeriodPath.second_integrable (p : PeriodPath m) (i j) :
    Integrable (m.integrand p.second i j) μ :=
  (m.F.integrable _ _).congr (m.acts_pair p.differentiated p.second_symmetric i j)

namespace AxialJet
variable (a : AxialJet q)

include a in
theorem trace (x) : (q.U 0 x).trace = 0 := by rw [← a.velocity]; exact (a.S x).tf

theorem adjoint (h k : H) : ⟪q.C 0 h,k⟫ = ⟪h,q.C 0 k⟫ := by
  rw [m.F.eval,m.F.eval]
  apply integral_congr_ae
  filter_upwards [q.acts h,q.acts k,m.F.skew h,m.F.skew k] with x e g r s
  simp only [e,g]
  exact Forms.adjoint (q.symmetric x) r s

include a in
theorem pp : probe (q.C 0) m.A m.A = 0 := by
  ext i j
  have z : ⟪q.C 0 (m.A i),m.A j⟫ = 0 := by
    rw [m.F.eval]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero X ℝ)
    filter_upwards [q.acts (m.A i),m.positive i,m.positive j] with x e b c
    simp only [e,b,c]
    exact Forms.positive_pair (q.symmetric x) (a.trace x) _ _
  simp only [probe,of_apply,z,mul_zero,Matrix.zero_apply]

include a in
theorem mm : probe (q.C 0) m.B m.B = 0 := by
  ext i j
  have z : ⟪q.C 0 (m.B i),m.B j⟫ = 0 := by
    rw [m.F.eval]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero X ℝ)
    filter_upwards [q.acts (m.B i),m.negative i,m.negative j] with x e b c
    simp only [e,b,c]
    exact Forms.negative_pair (q.symmetric x) (a.trace x)
      (negative_quaternion _) (negative_quaternion _)
  simp only [probe,of_apply,z,mul_zero,Matrix.zero_apply]

include a in
theorem opposite (i j) : ⟪q.C 0 (m.A i),q.C 0 (m.B j)⟫ = 0 := by
  rw [m.F.eval]
  refine Eq.trans (integral_congr_ae ?_) (integral_zero X ℝ)
  filter_upwards [q.acts (m.A i),q.acts (m.B j),m.positive i,m.negative j] with x e f b c
  simp only [e,f,b,c]
  exact Forms.cross_pair (q.symmetric x) (a.trace x) _ _

variable [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ]

include a in
theorem harmonic (i) : q.C 0 (m.A i) ∈ (m.F.exacts m.D)ᗮ := by
  have k (x) := (a.S x).harmonic (m.Y.flat x) ((m.plus i).a x) (m.Y.holonomy _ _)
  apply m.F.perpendicular m.D (a.smooth i (m.plus i).parallel)
    (fun x => (k x).1.1) (fun x => (k x).2)
  filter_upwards [q.acts (m.A i),m.positive i] with x e b
  simp only [e,b,TTFlat.act,a.velocity]

variable [CompleteSpace H]

include a in
theorem acceleration (i j) :
    HasDerivAt (deriv (fun s => q.u s i j))
      (correction m.p (m.variation (q.U 0)) i j + m.variation q.second i j) 0 := by
  let : CompleteSpace (m.F.exacts m.D) := by
    unfold FormSpace.exacts
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have inv : IsUnit (gram (q.u 0)).det := by
    rw [q.graph]
    exact isUnit_iff_ne_zero.mpr q.frame.plus.positive.det_pos.ne'
  have dc : HasDerivAt q.C (deriv q.C 0 - 0) 0 := by
    rw [sub_zero]; exact q.dC.hasDerivAt
  have h := q.period.acceleration q.center (q.transport a.traceZero) m.closedE m.closedK
    rfl dc (adjoint (q := q)) inv (by rw [q.plus]; exact a.pp) (by rw [q.minus]; exact a.mm)
    (by intro l; rw [congrFun q.plus l]; exact a.harmonic l) (by
      intro l n; rw [congrFun q.plus l,congrFun q.minus n]; exact a.opposite l n)
    (v := m.variation (q.U 0)) (by rw [q.plus,q.minus]; exact m.read q.acts q.symmetric) i j
  rwa [q.graph,sub_zero,q.plus,q.minus,m.read q.differentiated q.second_symmetric] at h

end AxialJet
end Ricci5.Kummer.Projection.Tensor
