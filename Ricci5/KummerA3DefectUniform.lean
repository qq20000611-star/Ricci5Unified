import Ricci5.KummerA3SmallDefect

/-! # Taking the supremum over centres and modes before the dyadic sum -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {I : ℕ → Type*} {σ K : ℝ}
namespace ShellDefect
variable (e : ShellDefect I σ K)

def loads (n j : ℕ) := insert 0 (Set.range (fun i => e.mass n i j))
def envelopeAt (n j : ℕ) := sSup (e.loads n j)

theorem envelope_le {c : ℝ} (n j : ℕ) (u : 0 ≤ c)
    (h : ∀ i, e.mass n i j ≤ c) : e.envelopeAt n j ≤ c := by
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  rintro _ (rfl|⟨i,rfl⟩)
  · exact u
  exact h i

theorem bounded (n j : ℕ) : BddAbove (e.loads n j) := by
  refine ⟨K * ratio (σ+2)^j,?_⟩
  rintro _ (rfl|⟨i,rfl⟩)
  · exact mul_nonneg e.constant (pow_nonneg (ratio_pos _).le _)
  exact e.majorize n i j

theorem envelope_nn (n j : ℕ) : 0 ≤ e.envelopeAt n j :=
  le_csSup (e.bounded n j) (Set.mem_insert _ _)

theorem envelope_major (n j : ℕ) : e.envelopeAt n j ≤ K * ratio (σ+2)^j :=
  e.envelope_le _ _ (mul_nonneg e.constant (pow_nonneg (ratio_pos _).le _))
    (fun _ => e.majorize _ _ _)

theorem envelope_dominates (n : ℕ) (i : I n) (j : ℕ) : e.mass n i j ≤ e.envelopeAt n j :=
  le_csSup (e.bounded n j) (mem_insert_of_mem _ (mem_range_self i))

theorem fixed (j : ℕ) : Tendsto (fun n => e.envelopeAt n j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x h => .of_forall fun n =>
    h.trans_le (e.envelope_nn n j),fun x h => ?_⟩
  let b := ((2:ℝ)^j)^4 * ratio σ^j
  have v := ratio_pos σ
  have p : 0 < b := by unfold b; positivity
  filter_upwards [e.core ((2:ℝ)^j) (by positivity) (x/2/b) (by positivity)] with n t
  refine lt_of_le_of_lt (e.envelope_le n j (half_pos h).le ?_) (half_lt_self h)
  intro i
  rw [e.rewrite,mul_comm]
  exact (le_div_iff₀ p).mp (t i j (by rw [Box.radius,mul_comm]))

end ShellDefect

end Ricci5.Kummer.MovingCap
