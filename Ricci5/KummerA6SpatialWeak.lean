import Ricci5.KummerA6Coefficients

/-! # A separated distribution equation with the actual spatial integrals -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Spatial
open Young Divergence
open scoped RealInnerProductSpace
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure X}

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
  {a b η : ℝ} {u v : ℝ → J}

variable (d : Data X J E F) (μ : Measure X)

/-- The principal term contains no derivatives of the continuous coefficients. -/
def Data.eval (u : ℝ → J) (w : J) (t : ℝ) :=
  (∫ x, ⟪d.D t x (d.val (u t) x),d.val w x⟫ ∂μ) +
  (∫ x, ⟪d.B t x (d.grad (u t) x),d.val w x⟫ ∂μ) -
  (∫ x, ⟪d.A t x (d.grad (u t) x),d.grad w x⟫ ∂μ) +
  (∫ x, ⟪d.source t x,d.val w x⟫ ∂μ)

def Data.mass (u : ℝ → J) (w : J) (t : ℝ) :=
  ∫ x, ⟪d.val w x,d.val (u t) x⟫ ∂μ

structure Weak (a b : ℝ) (u : ℝ → J) : Prop where
  strong : ContinuousOn u (Icc a b)
  time : ∃ γ C, 1 < γ+γ ∧ Path a b γ C (d.val ∘ u)
  eqn : ∃ s : Set J, Dense s ∧ ∀ w ∈ s,
    Time.Weak a b (d.mass μ u w) (d.eval μ u w)

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem Data.eval_eq (u : ℝ → J) (w : J) (t : ℝ) :
    (d.system μ).rhs u t w = d.eval μ u w t := by
  rw [System.rhs,add_apply,System.form,Data.eval,
    ←coefficient,←coefficient,←coefficient,←field]
  rfl

theorem Data.mass_eq (u : ℝ → J) (w : J) (t : ℝ) :
    ⟪(d.system μ).inc w,(d.system μ).inc (u t)⟫ = d.mass μ u w t :=
  field μ _ _

variable {d μ}

theorem Weak.solution (h : Weak d μ a b u) : Solution (d.system μ) a b u := by
  obtain ⟨γ,C,p,q⟩ := h.time
  obtain ⟨s,k,g⟩ := h.eqn
  refine ⟨h.strong,⟨γ,_,p,q.map (ContinuousMap.toLp 2 μ ℝ)⟩,s,k,?_⟩
  intro w e
  have f := g w e
  rw [show d.mass μ u w = _ from (funext (d.mass_eq μ u w)).symm,
    show d.eval μ u w = _ from (funext (d.eval_eq μ u w)).symm] at f
  exact f

end Spatial

end Ricci5.A6
