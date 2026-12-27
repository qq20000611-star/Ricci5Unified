import Ricci5.KummerPeriodNormalFrame
import Ricci5.KummerPeriodAlong
import Ricci5.KummerPeriodClosedTest

/-! Realization of the Green current by local tensor fields.
Only the values of the vector field on chart neighborhoods are
specified. Its derivative, divergence and integral are derived. -/
noncomputable section
open Bundle Manifold Set IsManifold MeasureTheory Filter
open scoped Manifold Topology Bundle ContDiff Matrix
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Type*} [TopologicalSpace L] {I : ModelWithCorners ℝ E L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace L M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g : SmoothRiemannianMetric I M) (b : Frame I M)
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

structure CurrentAt (x : M) (H Z : NormalData) where
  frame : NormalExtension g b x
  U : M → NormalData
  V : M → NormalData
  u : U x=H
  z : V x=Z
  du : ∀ i, NormalData.Along U (b x i) i
  dz : ∀ i, NormalData.Along V (b x i) i
  expansion : ∀ᶠ y in 𝓝 x, X y=∑ j, (U y).current (V y) j • frame.e j y

theorem current_derivative {x : M} {H Z : NormalData}
    (P : CurrentAt g b X x H Z) : fieldDerivative g b X x=H.dCurrent Z := by
  refine fieldDerivative_of_normal g b X P.frame
    (f:=fun j y => (P.U y).current (P.V y) j) P.expansion ?_
  intro i j
  simpa only [P.u,P.z] using! (P.du i).current_rate (P.dz i) j

structure RicciBackground (M : Type*) where
  R : M → Curv
  flat : ∀ x, FlatRicci (R x)
  T : ∀ x, PeriodTest (R x)
  H : M → NormalData
  comm : ∀ x, covariant (R x) (H x).val (H x).dd
  sym : ∀ x, (H x).valᵀ=(H x).val
  dd : ∀ x i j, ((H x).dd i j)ᵀ=(H x).dd i j

variable (D : RicciBackground (M:=M))
theorem ricci_pair_divergence (x : M)
    (p : CurrentAt g b X x (D.H x) (D.T x).field) :
    tensorPair (twiceRicci (D.H x).dd) (D.T x).field.val=divergenceG g X x := by
  rw [(D.T x).cancellation (D.flat x) (D.H x) (D.comm x) (D.sym x) (D.dd x),
    ← current_derivative g b X p,derivative_trace]

theorem ricci_pair_integral
    (p : ∀ x, CurrentAt g b X x (D.H x) (D.T x).field) :
    (∫ x, tensorPair (twiceRicci (D.H x).dd) (D.T x).field.val
      ∂riemannianVolumeMeasure (I:=I) (M:=M) g)=0 := by
  refine Eq.trans ?_ (integral_divergence_eq_zero_of_compact g X)
  exact integral_congr_ae (Eventually.of_forall (fun x => ricci_pair_divergence g b X D x (p x)))

end Ricci5.PeriodMoments.PeriodForm
