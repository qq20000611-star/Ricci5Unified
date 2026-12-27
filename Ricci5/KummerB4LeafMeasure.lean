import Ricci5.KummerB4MetricTest
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Closed fibre in a measurable trivialization, with normal rays and parallel transport -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] {g : Jet V} {b : Sharp V}

namespace Green
variable {U : Type*}

structure Leaf (U V κ : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ] where
  g : U → Jet V
  b : U → Sharp V
  metric : ∀ x, (g x).Metric (b x)
  e : U → Frame V κ
  ortho : ∀ x, Ortho (e x) (b x)
  path : U → V → ℝ → U
  move : U → V → ℝ → V → V
  origin : ∀ x v, path x v 0 = x
  initial : ∀ x v y, move x v 0 y = y
  complete : ∀ x v t y, ∑ i, (g (path x v t)).val (move x v t ((e x).e i)) y •
    move x v t ((e x).e i) = y

namespace Leaf
variable {s : Leaf U V κ} {h z : U → Jet V}
variable (s : Leaf U V κ)

def moved (x : U) (v : V) (t : ℝ) : Frame V κ where
  e i := s.move x v t ((s.e x).e i)
  l i := (s.g (s.path x v t)).val (s.move x v t ((s.e x).e i))
  expand := s.complete x v t

omit [FiniteDimensional ℝ V] in
theorem orthogonal (x : U) (v : V) (t : ℝ) :
    Ortho (s.moved x v t) (s.b (s.path x v t)) :=
  fun _ => (s.metric _).left _

def D (h : U → Jet V) (x : U) := cov (s.g x) (s.b x) (h x)
def DD (h : U → Jet V) (x : U) := second (s.g x) (s.b x) (h x)

structure Smooth (h : U → Jet V) : Prop where
  sym : ∀ x, (h x).Sym
  first : ∀ x v i j, HasDerivAt (fun t =>
    (h (s.path x v t)).val (s.move x v t i) (s.move x v t j))
    (s.D h x v i j) 0
  second : ∀ x v u i j, HasDerivAt (fun t =>
    s.D h (s.path x v t) (s.move x v t u) (s.move x v t i) (s.move x v t j))
    (s.DD h x v u i j) 0

def current (h z : U → Jet V) (x : U) (u : V) :=
  inner (s.e x) (s.D h x u) (z x).val

def flux (h z : U → Jet V) (x : U) (u : V) :=
  s.current h z x u - s.current z h x u

def rate (f : U → V → ℝ) (x : U) (v : V) :=
  deriv (fun t => f (s.path x v t) (s.move x v t v)) 0

def div (f : U → V → ℝ) (x : U) := ∑ i, s.rate f x ((s.e x).e i)

open MeasureTheory
/-- Geometric Stokes input for arbitrary admissible compactly supported C¹
    one-forms. The measure is the Riemannian volume in the chosen charts. -/
structure Closed [MeasurableSpace U] (μ : Measure U) (C1 : (U → V → ℝ) → Prop) : Prop where
  stokes : ∀ f, C1 f → ∫ x, s.div f x ∂μ = 0
end Leaf
end Green

end Ricci5.Kummer.Residual
