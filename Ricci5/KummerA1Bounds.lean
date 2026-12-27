import Ricci5.KummerA1TwoToOne

/-! # Metric, connection and gauge bounds in fixed coordinates on the model box -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


structure Coefficient (D : Set Y) (a q : ℝ) (A : Y → Scalar) : Prop where
  first : NormOnBoxes D a 1 q A
  derivative : Differentiated D a 0 q A

theorem coefficient_of_norm {U : Y → Scalar} {q : ℝ} (f : NormOnBoxes D a 1 q U) :
    Coefficient D a q U := ⟨f,f.derivative⟩

structure Principal (D : Set Y) (a q : ℝ) (F : Scalar) : Prop where
  top : Rescaled D a 2 q F
  lower : Coefficient D a q (fun _ => F)

theorem principal [OpenD D] {q : ℝ} (p : Fraction a) (m : Scales D a 2 q F)
    (f : Smooth D F) : Principal D a q F :=
  ⟨m.rescale (fun _ => f),coefficient_of_norm (m.lower p f).rescale⟩

structure MetricBounds (D : Set Y) (a : ℝ) (G : MF Ix) : Prop where
  quadratic : ∀ b c, Principal D a 2 (metricError G b c)
  mixed : ∀ i : N, Principal D a (2+a) (G 0 i.succ)
  mixed' : ∀ i : N, Principal D a (2+a) (G i.succ 0)

theorem MetricScales.bounds [OpenD D] (h : MetricScales D a G)
    (p : Fraction a) (m : RM D a 2 G) : MetricBounds D a G :=
  ⟨fun i j => principal p (h.quadratic i j) ((m i j).smooth.sub (Smooth.const D _)),
    fun i => principal p (h.mixed i) (m _ _).smooth,
    fun i => principal p (h.mixed' i) (m _ _).smooth⟩

structure GaugeBounds (D : Set Y) (a : ℝ) (Z : Scalar) (A : MF N) (W : VF Ix) : Prop where
  axisJet : GaugeJet D Z A W
  regular : ∀ i, Reg D a 1 (W i)
  origin : Reg D a 1 (w₀ Z)
  slopes : RM D a 0 (W₁ Z A)
  axial : Coefficient D a 2 (fun _ => W 0-w₀ Z)
  normal : ∀ i : N, Coefficient D a 1 (fun _ => W i.succ)
  frozenJet : ∀ i, Coefficient D a (1+a) (remainder W (W₁ Z A) i)
  pointwise : ∀ i, Decay D (1+a) (fun z => remainder W (W₁ Z A) i z z)

end Ricci5.Kummer.AxisChart
