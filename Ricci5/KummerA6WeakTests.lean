import Ricci5.KummerA6Product
import Ricci5.KummerA6Frozen

/-! # Agreement with classical integration and a weak fixed-test equation -/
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

variable (B : E →L[ℝ] F →L[ℝ] G) [CompleteSpace G]

theorem weak_tests {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (ι : J →L[ℝ] E) {u : ℝ → J} {R : ℝ → J →L[ℝ] G}
    (h : Path a b γ C (ι ∘ u)) (k : Path a b β D g) (p : 1 < γ+β)
    (i : Sewing.Sub a b x y) (c : ContinuousOn u (Icc a b)) (v : ContinuousOn R (Icc a b))
    (e : ∀ w : J, ∀ ⦃s t⦄, Sewing.Sub a b s t → B (ι w) (g t - g s) = ∫ r in s..t, R r w) :
    integral B (ι ∘ u) g x y = ∫ t in x..y, R t (u t) := by
  refine (control B h k p).frozen (R:=fun s t => R t (u s)) i ?_ (fun s _ j => e (u s) j)
  have m : ContinuousOn (fun z : ℝ × ℝ => R z.2) (Icc a b ×ˢ Icc a b) :=
    v.comp continuous_snd.continuousOn fun _ w => w.2
  exact m.clm_apply (c.comp continuous_fst.continuousOn fun _ w => w.1)

theorem classical [CompleteSpace F] {r : ℝ → F} (h : Path a b γ C f) (k : Path a b β D g)
    (p : 1 < γ+β) (i : Sewing.Sub a b x y)
    (c : ContinuousOn r (Icc a b)) (v : ∀ t ∈ Ioo a b, HasDerivAt g (r t) t) :
    integral B f g x y = ∫ t in x..y, B (f t) (r t) := by
  refine (control B h k p).frozen (R:=fun s t => B (f s) (r t)) i ?_ ?_
  · have m : ContinuousOn (fun z : ℝ × ℝ => f z.1) (Icc a b ×ˢ Icc a b) :=
      h.cont.comp continuous_fst.continuousOn fun _ w => w.1
    exact (B.continuous.comp_continuousOn m).clm_apply
      (c.comp continuous_snd.continuousOn fun _ w => w.2)
  intro s t j
  rw [(B (f s)).intervalIntegral_comp_comm (j.int c),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le j.order
      (k.cont.mono (Icc_subset_Icc j.left j.right))
      (fun r u => v r ⟨lt_of_le_of_lt j.left u.1,lt_of_lt_of_le u.2 j.right⟩) (j.int c)]
  rfl

theorem distribution [CompleteSpace E] {r : ℝ → E}
    (h : Path a b γ C f) (k : Path a b β D g) (p : 1 < γ+β) (i : Sewing.Sub a b x y)
    (c : ContinuousOn r (Icc a b)) (v : ∀ t ∈ Ioo a b, HasDerivAt f (r t) t)
    (u : f x = 0) (w : f y = 0) :
    integral B f g x y = -(∫ t in x..y, B (r t) (g t)) := by
  have l := by_parts B h k p i
  rw [classical B.flip k h ((add_comm γ β) ▸ p) i c v,w,u,map_zero] at l
  simpa only [zero_apply,sub_self,zero_sub,ContinuousLinearMap.flip_apply]
    using eq_sub_of_add_eq l

end Young

end Ricci5.A6
