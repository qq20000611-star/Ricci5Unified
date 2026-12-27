import Ricci5.KummerB4Differentiate

/-! # Exact heat identity for the zero moment at finite regularity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {J U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E]
open MeasureTheory
variable {μ : Measure U} {r : J → ℝ → J}
  {Q Q' : J → U → Dual E} {f f' : J → U → E}

structure Field (J U E : Type*) where
  val : J → U → E
  time : J → U → E
  axial : J → U → E
  square : J → U → E

structure Motion (μ : Measure U) (t q : J → ℝ → J) (f : Field J U E) : Prop where
  time : Vary μ t f.val f.time
  axial : Vary μ q f.val f.axial
  square : Vary μ q f.axial f.square

structure Moment (μ : Measure U) (Z : Field J U (Dual E)) (w : Field J U E) : Prop where
  motion : ∃ t q, Motion μ t q Z ∧ Motion μ t q w
  zero : ∀ j, pairing μ Z.val w.val j = 0

variable [IsFiniteMeasure μ] {Z : Field J U (Dual E)} {w : Field J U E}

theorem Moment.heat (p : Moment μ Z w) (j : J) :
    pairing μ Z.val w.time j - pairing μ Z.val w.square j =
    -pairing μ Z.time w.val j + 2*pairing μ Z.axial w.axial j + pairing μ Z.square w.val j := by
  obtain ⟨t,q,a,b⟩ := p.motion
  have u := a.time.zero b.time p.zero j
  have z := a.axial.zero b.axial p.zero
  have diff := (a.square.pair b.axial j).add (a.axial.pair b.square j)
  have e := diff.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => z _))
  linarith

theorem Moment.integrable (p : Moment μ Z w) (j : J) :
    Integrable (component Z.val w.time j) μ ∧ Integrable (component Z.val w.square j) μ ∧
    Integrable (component Z.time w.val j) μ ∧ Integrable (component Z.axial w.axial j) μ ∧
    Integrable (component Z.square w.val j) μ := by
  obtain ⟨t,q,a,b⟩ := p.motion
  exact ⟨(a.time.base.scalar b.time.tangent).integrable a.time.origin j,
    (a.axial.base.scalar b.square.tangent).integrable a.axial.origin j,
    (a.time.tangent.scalar b.time.base).integrable a.time.origin j,
    (a.axial.tangent.scalar b.axial.tangent).integrable a.axial.origin j,
    (a.square.tangent.scalar b.axial.base).integrable a.axial.origin j⟩
end Testing

end Ricci5.Kummer.Residual
