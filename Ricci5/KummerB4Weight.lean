import Ricci5.KummerB4NearbyPair

/-! # Multiplication by a box scale and positive relative bounds -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

def fixed (w : I → ℝ) : Points I → ℝ := fun z => w z.1

theorem H.fixed (d : Grid I) (hw : ∀ i, 0 ≤ w i) : H d w (Residual.fixed w) := by
  refine ⟨1,le_rfl,?_,?_⟩
  · intro i; simp [Residual.fixed,abs_of_nonneg (hw _)]
  · intro i; simpa [Residual.fixed] using mul_nonneg (hw i) (d.nonneg _)

theorem H.atScale (h : H d w f) (hu : ∀ i, 0 ≤ u i) :
    H d (u*w) (fun x => u x.1 • f x) := h.scale hu

theorem H.mulScale {p : Points I → ℝ} (h : H d w p) (hu : ∀ i, 0 ≤ u i) :
    H d (u*w) (fun x => u x.1 * p x) := h.scale hu

theorem H.shrink (h : H d w f) {a : I → ℝ} (hz : ∀ i, 0 ≤ a i)
    {C : ℝ} (hu : ∀ i, a i ≤ C) :
    H d w (fun x => a x.1 • f x) :=
  (h.atScale hz).weaken (max 1 C) (le_max_left _ _) fun i =>
    mul_le_mul_of_nonneg_right ((hu i).trans (le_max_right _ _)) (h.nonneg i)

omit [NormedSpace ℝ E] in
theorem H.zero_left {z : E} (h : H d w (fun i => f i - z)) (e : z = 0) : H d w f :=
  h.congr fun _ => by simp [e]

omit [NormedSpace ℝ E] in
theorem Nearby.insert (h : H d 1 g) (k : H d w f) {C : ℝ} (e : ∀ i, w i ≤ C) :
    Nearby d w (fun x => g x + f x) g :=
  ⟨h.add (k.bounded e),h,k.congr fun _ => (add_sub_cancel_left _ _).symm⟩

end Ricci5.Kummer.Residual
