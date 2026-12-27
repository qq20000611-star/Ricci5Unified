import Ricci5.KummerB4Operations

/-! # Sums of component estimates and small geometric factors -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    [NormedAddCommGroup G]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

theorem H.sum {ι : Type*} [Fintype ι] {A : ι → Points I → E}
    (hw : ∀ x, 0 ≤ w x)
    (h : ∀ i, H d w (A i)) : H d w (fun x => ∑ i, A i x) := by
  classical
  suffices ∀ S : Finset ι, H d w (fun x => ∑ i ∈ S, A i x) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using H.zero (E:=E) d hw
  | @insert i S hi e => simpa only [Finset.sum_insert hi] using (h i).add e

structure Small (w : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  le : ∀ i, w i ≤ 1

namespace Small
variable (p : Small w)
include p
theorem fixed (d : Grid I) : H d 1 (Residual.fixed w) :=
  (H.fixed d p.nonneg).bounded p.le
theorem sq (i : I) : (w i)^2 ≤ w i := by
  rw [pow_two]; exact mul_le_of_le_one_left (p.nonneg i) (p.le i)
theorem mul (e : Small u) : Small (w*u) :=
  ⟨fun i => mul_nonneg (p.nonneg i) (e.nonneg i),fun i =>
    (mul_le_of_le_one_left (e.nonneg _) (p.le _)).trans (e.le i)⟩
theorem square : Small (w^2) := by simpa only [pow_two] using p.mul p
end Small

end Ricci5.Kummer.Residual
