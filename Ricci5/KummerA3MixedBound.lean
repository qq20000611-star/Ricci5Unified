import Ricci5.KummerA3DiffusionBound

/-! # The uncombined q_z bound suffices for the mixed term -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Ricci5.PeriodMoments
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {μ : Measure U} [IsFiniteMeasure μ]
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : Problem X Y Z} {ι : Type*}
variable {a : Model p ι μ E} {i : ι}
variable {b : Box} {α K σ geo : ℝ} {r : Reference μ b K}

omit [CompleteSpace E] in
theorem smul_box {f : AxialPoint → ℝ} {g : AxialPoint → E} {M B : ℝ}
    (u : 0 ≤ M) (v : 0 ≤ B)
    (h : BoxBound b.domain α f M) (k : BoxBound b.domain α g B) :
    BoxBound b.domain α (fun x => f x • g x) (2*M*B) := by
  constructor
  · intro x hx
    rw [norm_smul]
    exact (mul_le_mul (h.size _ hx) (k.size _ hx) (norm_nonneg _) u).trans (by nlinarith)
  intro x hx y hy
  rw [show f x • g x - f y • g y = (f x-f y) • g x + f y • (g x-g y) from
    by rw [sub_smul,smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (h.diff x hx y hy) (k.size _ hx)
    (norm_nonneg _) (by positivity)) (mul_le_mul (h.size _ hy) (k.diff x hx y hy)
      (norm_nonneg _) u)).trans_eq (by ring)

omit [CompactSpace U] [BorelSpace U] [SecondCountableTopology U] [IsFiniteMeasure μ] [CompleteSpace E] in
theorem mixed_bound {C D K₀ Q : ℝ} {S : Set U} (d : Diffusion a.s b C D)
    (hal : α ∈ Ioo (0:ℝ) 1) (p : 0 ≤ Q) (k : 0 ≤ K₀)
    (cap : 2*(4*C+2*C*D)*K₀ ≤ K)
    (u : ∀ᵐ y ∂r.ν.restrict S, BoxBound b.domain α
      (fun x => r.applyDual (a.qz i) x y) (K₀*Q)) :
    r.DualBound (a.mixed i) α Q S := by
  have := d.size
  have := d.budget
  filter_upwards [u] with y hy
  have j := (smul_box (by positivity) (mul_nonneg k p) (d.estimate hal) hy).mono
    (show 2*(4*C+2*C*D)*(K₀*Q) ≤ K*Q by
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right cap p)
  simpa only [Reference.applyDual,Reference.dual,Reference.value,ContinuousMap.coe_mk,
    Model.mixed,cross,ContinuousMap.smul_apply,smul_comm (r.jac y)] using j

end Fibre

end Ricci5.Kummer.MovingCap
