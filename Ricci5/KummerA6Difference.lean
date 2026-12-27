import Ricci5.KummerA6Testing

/-! # Subtraction of weak evolutions in distinct spatial and time norms -/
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

omit [NormedSpace ℝ E] in
theorem Path.sub {w : ℝ → E} (h : Path a b γ C f) (k : Path a b γ D w) :
    Path a b γ (C+D) (fun t => f t-w t) := by
  refine ⟨h.pos,add_nonneg h.nn k.nn,?_⟩
  intro s m t n
  rw [show f t-w t-(f s-w s) = (f t-f s)-(w t-w s) by abel,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.inc _ m _ n) (k.inc _ m _ n))

theorem Tested.sub {r : ℝ → F} {U : ℝ → J →L[ℝ] ℝ}
    (j : Tested a b B ι g R) (l : Tested a b B ι r U) (i : a ≤ b)
    (h : ContinuousOn g (Icc a b)) (k : ContinuousOn r (Icc a b)) :
    Tested a b B ι (fun t => g t-r t) (fun t => R t-U t) := by
  refine ⟨j.cont.sub l.cont,?_⟩
  intro w
  simp only [map_sub,sub_apply]
  exact (j.weak w).sub (l.weak w) i ((B (ι w)).continuous.comp_continuousOn h)
    (j.cont.clm_apply continuousOn_const) ((B (ι w)).continuous.comp_continuousOn k)
    (l.cont.clm_apply continuousOn_const)

theorem Tested.diff {w : ℝ → J} {U : ℝ → J →L[ℝ] ℝ} {P : E →L[ℝ] E →L[ℝ] ℝ}
    (j : Tested a b P ι (ι ∘ u) R) (l : Tested a b P ι (ι ∘ w) U)
    (i : a ≤ b) (h : Path a b γ C (ι ∘ u)) (k : Path a b γ D (ι ∘ w)) :
    Tested a b P ι (ι ∘ (u-w)) (fun t => R t-U t) ∧ Path a b γ (C+D) (ι ∘ (u-w)) := by
  have e : ι ∘ (u-w) = fun t => (ι ∘ u) t - (ι ∘ w) t := by
    ext t
    exact map_sub _ _ _
  rw [e]
  exact ⟨j.sub l i h.cont k.cont,h.sub k⟩

end Young

end Ricci5.A6
