import Ricci5.KummerA6Energy

/-! # Testing on a dense set of smooth spatial sections suffices -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Young
open Sewing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b x y z γ β C D : ℝ} {f : ℝ → E} {g : ℝ → F}

variable {J K : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] {u : ℝ → J} {v : ℝ → K}
  {ι : J →L[ℝ] E} {κ : K →L[ℝ] F} {R : ℝ → J →L[ℝ] ℝ} {S : ℝ → K →L[ℝ] ℝ}
  {B : E →L[ℝ] F →L[ℝ] ℝ}

theorem Tested.of_dense {s : Set J} (m : Dense s) (i : a ≤ b)
    (h : ContinuousOn g (Icc a b)) (c : ContinuousOn R (Icc a b))
    (e : ∀ w ∈ s, Time.Weak a b (fun t => B (ι w) (g t)) (fun t => R t w)) :
    Tested a b B ι g R := by
  have v (w : J) : ContinuousOn (fun t => B (ι w) (g t)) (Icc a b) :=
    (B (ι w)).continuous.comp_continuousOn h
  have d (w : J) : ContinuousOn (fun t => R t w) (Icc a b) := c.clm_apply continuousOn_const
  refine ⟨c,fun w => Time.Weak.of_deriv i (v w) (d w) (fun _ t =>
    Time.deriv_of_increment (d w) ?_ t)⟩
  intro x y j
  rw [←map_sub,←ContinuousLinearMap.intervalIntegral_apply (j.int c) w]
  let U := (B.flip (g y-g x)).comp ι
  let V := ∫ t in x..y, R t
  have u : EqOn U V s := by
    intro z l
    change B (ι z) (g y-g x) = V z
    unfold V
    rw [map_sub,ContinuousLinearMap.intervalIntegral_apply (j.int c)]
    exact (e z l).increment (v z) (d z) j
  exact u.closure U.continuous V.continuous (m w)

theorem Path.map (L : E →L[ℝ] F) (h : Path a b γ C f) :
    Path a b γ (‖L‖*C) (L ∘ f) := by
  refine ⟨h.pos,mul_nonneg (norm_nonneg L) h.nn,?_⟩
  intro s i t j
  simp only [Function.comp_apply,←map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.inc _ i _ j) (norm_nonneg L))

end Young

end Ricci5.A6
