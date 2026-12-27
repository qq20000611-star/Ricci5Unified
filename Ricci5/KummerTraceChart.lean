import Ricci5.KummerPeriodNormalFrame
import Ricci5.KummerPeriodAlong
import Ricci5.KummerScalarVariation
import Ricci5.KummerTraceRigidity

/-! A normal orthonormal frame calculation of the actual scalar
Laplacian on a closed four-manifold. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal Bundle
namespace Ricci5.CompactFibre
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [I.Boundaryless] [T2Space X] [CompactSpace X] [SigmaCompactSpace X]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {G : ℝ → SmoothRiemannianMetric I X} {t : ℝ}

open Ricci5.PeriodMoments.PeriodForm Ricci5.EguchiHanson
open DifferentialGeometry.Geometry.Connection Matrix

theorem rate_value {x : X} {v : TangentSpace I x} {f h : X → ℝ}
    {a : ℝ} (r : Rate v f a) (e : h =ᶠ[𝓝 x] f) :
    mfderiv I 𝓘(ℝ,ℝ) h x v = a := by
  rw [e.mfderiv_eq (I:=I) (I':=𝓘(ℝ,ℝ))]
  exact r.2

theorem zero_rate {x : X} {v : TangentSpace I x} {f : X → ℝ}
    {a : ℝ} (r : Rate v f a) (e : ∀ᶠ y in 𝓝 x, f y=0) : a=0 := by
  have z := rate_value (h:=fun _ => 0) r (EventuallyEq.symm e)
  rw [mfderiv_const] at z
  exact z.symm

variable (g : SmoothRiemannianMetric I X) (b : Frame I X) (f : C^∞⟮I, X; ℝ⟯)

/-- In an orthonormal extension the connection terms do not disappear
off the centre. Their contribution to the differentiated trace vanishes. -/
def frameTerm (connMat U : Mat4) (j k : Fin 4) : ℝ :=
  ∑ a, (connMat j a * U a k + connMat k a * U j a)

theorem frameTerm_trace (connMat U : Mat4) (s : ∀ j a, connMat j a= -connMat a j) :
    ∑ j, frameTerm connMat U j j=0 := by
  simp only [frameTerm,Finset.sum_add_distrib]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ => by rw [s a j,neg_mul,neg_add_cancel]

structure TraceChart (x : X) where
  frame : NormalExtension g b x
  U : X → NormalData
  ortho : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
    v=∑ j, g.inner y v (frame.e j y) • frame.e j y
  scalar : ∀ᶠ y in 𝓝 x, f y=trace (U y).val
  connMat : X → Fin 4 → Mat4
  skew : ∀ᶠ y in 𝓝 x, ∀ i j a, connMat y i j a= -connMat y i a j
  first : ∀ᶠ y in 𝓝 x, ∀ i j k,
    Rate (frame.e i y) (fun z => (U z).val j k)
      ((U y).d i j k + frameTerm (connMat y i) (U y).val j k)
  second : ∀ i, NormalData.Along U (b x i) i
  symmetry : ∀ i j, ((U x).dd i j)ᵀ=(U x).dd i j
  equation : twiceRicci (U x).dd=0
  gauge : ∀ᶠ y in 𝓝 x, (U y).bianchi=0

theorem gradient_eq {x : X} (p : TraceChart g b f x) :
    ∀ᶠ y in 𝓝 x, gradG (I:=I) g f y =
      ∑ j, trace ((p.U y).d j) • p.frame.e j y := by
  filter_upwards [p.ortho,p.first,p.skew,eventually_eventually_nhds.mpr p.scalar] with y a c s z
  refine (a _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  have d : Rate (p.frame.e j y) (fun w => trace ((p.U w).val)) (trace ((p.U y).d j)) :=
    by
      have r := Rate.sum (fun k => c j k k)
      rw [Finset.sum_add_distrib,frameTerm_trace _ _ (s j),add_zero] at r
      exact r
  rw [grad_g_apply,inner_gradFun,rate_value d (h:=fun w => f w) z]

theorem laplace_trace {x : X} (p : TraceChart g b f x) :
    ΔG (I:=I) g f x = ∑ i, trace ((p.U x).dd i i) := by
  let Y := gradG (I:=I) g f
  let A : Mat4 := fun i j => trace ((p.U x).dd i j)
  have eq : fieldDerivative g b Y x=A := by
    apply fieldDerivative_of_normal g b Y p.frame
      (f:=fun j y => trace ((p.U y).d j)) (gradient_eq g b f p)
    exact fun i j => Rate.sum (fun k => (p.second i).d j k k)
  change divergenceG g Y x=_
  rw [← derivative_trace g b Y x,eq]
  rfl

theorem chart_harmonic {x : X} (p : TraceChart g b f x) :
    ΔG (I:=I) g f x = 0 := by
  rw [laplace_trace g b f p]
  apply harmonic_trace_of_linearized p.symmetry p.equation
  ext i j
  exact zero_rate ((p.second i).bianchi_rate j)
    (p.gauge.mono fun _ h => congrFun h j)

end Ricci5.CompactFibre
